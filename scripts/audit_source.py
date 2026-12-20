# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""The source half of the forbidden-construct audit (PLAN.md, *Proofs*).

Usage: python3 -I scripts/audit_source.py [--header-only] FILE...

With `--header-only` (for the checking tools in scripts/, whose strings
name the forbidden constructs), only the licence header is checked.

Lexes each Lean file and drops comments (with nesting). It recognises
string literals (including raw strings r"..." / r#"..."#) and character
literals only so that comment markers inside them do not start comments.
Their contents are still scanned, which is conservative: an interpolated
string's terms are code. An interpolated string's terms may hold strings
of their own (`string_end`), as the terms of `s!`, `m!` and `f!` strings. It reports these forbidden tokens: `sorry`,
`sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `native` (for `+native` and
`(config := { native := true })`), `extern`, `implemented_by`,
`ofReduceBool` and `reduceBool`. Also checks the licence header. Exits 1 on any finding,
2 on a lexing error (an unterminated comment or string).
"""
import re
import sys

HEADER = "/-\nCopyright (c) 2026 Lean FRO, LLC.\nReleased under the Apache License 2.0; see LICENSE and NOTICE.\n-/\n"
FORBIDDEN = re.compile(
    r"(?<![A-Za-z0-9_.'!?])(sorry|admit|axiom|opaque|native_decide|native|extern|implemented_by|ofReduceBool|reduceBool)(?![A-Za-z0-9_'!?])"
    # `sorryAx` also as the last component of a qualified name (`_root_.sorryAx`).
    r"|(?<![A-Za-z0-9_'!?])sorryAx(?![A-Za-z0-9_'!?])")


def ident_char(c):
    """A character that continues an identifier (so a following `'` is a
    prime, not a character literal). Unicode letters count; Unicode
    brackets and symbols such as `⟨` do not."""
    return c.isalnum() or c in "_'!?."


class LexError(Exception):
    pass


INTERP = re.compile(r"(?<![A-Za-z0-9_'!?.])[smf]!$")


def skip_trivia(src, j):
    """If a comment or a character literal starts at `src[j]`, its end;
    else `j`."""
    n = len(src)
    if src.startswith("--", j):
        k = src.find("\n", j)
        return n if k < 0 else k
    if src.startswith("/-", j):
        depth, k = 1, j + 2
        while depth > 0:
            if k >= n:
                raise LexError(f"unterminated comment at offset {j}")
            if src.startswith("/-", k):
                depth += 1; k += 2
            elif src.startswith("-/", k):
                depth -= 1; k += 2
            else:
                k += 1
        return k
    if src[j] == "'" and (j == 0 or not ident_char(src[j - 1])):
        m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'])'", src[j:])
        if m:
            return j + len(m.group(0))
    return j


def string_end(src, i):
    """The end of the string literal opening at `src[i]`. In an
    interpolated string (`s!"…"`, `m!"…"`, `f!"…"`) a `{…}` is a term,
    which may hold strings, character literals and comments of its own, so
    they are matched; `\\{` is a literal brace."""
    interp = INTERP.search(src, 0, i) is not None
    n, j = len(src), i + 1
    while True:
        if j >= n:
            raise LexError(f"unterminated string at offset {i}")
        if src[j] == "\\":
            j += 2
        elif src[j] == '"':
            return j + 1
        elif interp and src[j] == "{":
            depth, j = 1, j + 1
            while depth > 0:
                if j >= n:
                    raise LexError(f"unterminated interpolation at offset {i}")
                k = skip_trivia(src, j)
                if k != j:
                    j = k
                    continue
                if src[j] == '"':
                    j = string_end(src, j)
                    continue
                if src[j] == "{":
                    depth += 1
                elif src[j] == "}":
                    depth -= 1
                j += 1
        else:
            j += 1


def strip(src):
    """Replace comments and character literals by spaces, keeping newlines."""
    out = []
    i, n = 0, len(src)

    def blank(s):
        return "".join("\n" if c == "\n" else " " for c in s)

    while i < n:
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(blank(src[i:j])); i = j
        elif src.startswith("/-", i):
            depth, j = 1, i + 2
            while depth > 0:
                if j >= n:
                    raise LexError(f"unterminated comment at offset {i}")
                if src.startswith("/-", j):
                    depth += 1; j += 2
                elif src.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            out.append(blank(src[i:j])); i = j
        elif c == "r" and (i == 0 or not ident_char(src[i - 1])) and re.match(r'r#*"', src[i:]):
            hashes = re.match(r'r(#*)"', src[i:]).group(1)
            close = '"' + hashes
            j = src.find(close, i + 2 + len(hashes))
            if j < 0:
                raise LexError(f"unterminated raw string at offset {i}")
            j += len(close)
            out.append(src[i:j]); i = j
        elif c == '"':
            j = string_end(src, i)
            out.append(src[i:j]); i = j
        elif c == "'" and (i == 0 or not ident_char(src[i - 1])):
            m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'])'", src[i:])
            if m:
                out.append(blank(m.group(0))); i += len(m.group(0))
            else:
                out.append(c); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


def main(files):
    header_only = bool(files) and files[0] == "--header-only"
    if header_only:
        files = files[1:]
    status = 0
    if not files:
        print("audit: no files given", file=sys.stderr)
        return 2
    for f in files:
        src = open(f, encoding="utf-8").read()
        if not src.startswith(HEADER):
            print(f"{f}: missing the licence header"); status = max(status, 1)
        if header_only:
            continue
        try:
            code = strip(src)
        except LexError as e:
            print(f"{f}: {e}"); return 2
        for k, line in enumerate(code.split("\n"), 1):
            for m in FORBIDDEN.finditer(line):
                print(f"{f}:{k}: forbidden `{m.group(0)}`"); status = max(status, 1)
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
