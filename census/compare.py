"""Checks the last paragraph after Table tab:classes in schur.tex, which compares Schur forcing with the methods in thm:Q(a)-(c) for the
580 connected graphs of order at most 10 with M < Zh.

    python3 compare.py

It compiles methods.c and runs it on graphs.txt, with the classes of thm:threeclasses taken from depth.jsonl. It takes about 15 seconds
and needs a C compiler and only the Python standard library."""
import json, os, subprocess, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)))


def check(text, ok):
    print(("ok    " if ok else "FAIL  ") + text, flush=True)
    if not ok:
        sys.exit(1)


def settled(mode, bound):
    """the graphs g for which the methods show that M(g) <= bound[g]"""
    text = "".join("%s %d\n" % x for x in bound.items())
    out = [l.split() for l in subprocess.run(["./methods", str(mode)], input=text, capture_output=True, text=True, check=True).stdout.splitlines()]
    assert [x[0] for x in out] == list(bound)
    return {g for g, d, count, example in out if count == "0"}


if __name__ == "__main__":
    subprocess.run(["cc", "-O3", "-o", "methods", "methods.c"], check=True)
    M = {l.split()[0]: int(l.split()[3]) for l in open("graphs.txt")}
    depth = {x["g"]: x["depth"] for x in map(json.loads, open("depth.jsonl"))}
    ab, c = {g for g in M if depth[g]}, {g for g in M if depth[g] is None}
    check("498 graphs are in classes (a) and (b), and 82 are in class (c)", len(ab) == 498 and len(c) == 82)
    one = settled(1, M)
    check("a single elimination for each loop set, as in cor:sieve, gives M for each of the 498 graphs", ab <= one)
    check("the methods in thm:Q(a)-(c) do not give M for any of the 82 graphs", not c & (one | settled(2, M)))
    check("as a control, the methods never give a bound below M", not settled(2, {g: m - 1 for g, m in M.items()}))
    check("the methods do not settle the loop set of Q in which every vertex is looped, and it is the only one that is left after one elimination",
          subprocess.run(["./methods", "1"], input="JCOf?wytVw? 5\n", capture_output=True, text=True).stdout.split()[2:]
          == ["1", "0,1,2,3,4,5,6,7,8,9,10"] and "JCOf?wytVw?" not in settled(2, {"JCOf?wytVw?": 5}))
