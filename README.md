# Schur forcing code

Programs that compute the Schur forcing number Zh_S(G) and its depth-k version Zh_S^(k)(G), written for the computer checks in `schur.tex` (Overleaf project "Schur forcing"). Graphs are given in graph6 format, and vertex labels are the graph6 labels, numbered from 0, unless a program says otherwise. For the graphs in the paper, v_i is vertex i - 1 of the string.

## Requirements

- Python 3 with `networkx`, `sympy` and `python-sat` (`python3 -m pip install networkx sympy python-sat`)
- a C compiler
- Singular, for the Gröbner basis scripts in `F/` and `census/groebner.py` (`pip install passagemath-singular`, or `apt install singular` on Ubuntu)
- nauty, only for `enhanced-zf/schf.c` and `enhanced-zf/hybf.c` (`apt install nauty libnauty-dev` on Ubuntu)

## Programs

`deep.py` computes Zh_S^(k)(G) over admissible configurations with a SAT solver. It follows the definition of depth-k Schur forcing in the paper, with any connected set of at most k vertices as a pivot set. Use it for every depth k >= 2.

    python3 deep.py 'HFzf~z{' 2

`zh.c` (with `sf.h`) computes Zh_S(G), that is, depth 1. It reads one graph per line.

    gcc -O2 -o zh zh.c
    echo 'H{S{iSf' | ./zh

`schur_check.py` computes Zh(G) and Zh_S(G) in plain Python. It shares no code with the C programs and is slower, so it is best used as a check.

    python3 schur_check.py HCQebjK

`sch.c` computes Zh(G) and a depth-k value, and it tests the cut vertex formula unless `nocut` is given. The output is the graph, its order, Zh, the depth-k value, whether there is a cut vertex, and whether the formula fails. For k >= 2 it does not impose admissibility, so its value is only an upper bound for Zh_S^(k)(G). It is the same file as `sch.c` in hunnellm/enhanced-zf.

    gcc -O2 -o sch sch.c
    echo HCQebjK | ./sch 1 nocut

`generic.py` gives the forcing number of the generic configuration (every vertex looped, every minor that is not the zero polynomial nonzero) at depths 1 to kmax. It imports `deep.py`.

    python3 generic.py 'H{S{iSf' 4

`check_searches.py` confirms the zero forcing numbers of G_0 in the paper by exhaustive search. The proof of Proposition `prop:G0` cites it for the fact that no three vertices color G_0 when v_3, v_4, v_5 and v_7 are looped. It uses the labels v_1, ..., v_n of the paper and only the Python standard library, and it shares no code with the other programs. The run takes about a second.

    python3 check_searches.py

The folder `F` holds the checks for the graph F of order 9 in Proposition `prop:F`. It has its own README.

The folder `Q` holds the checks for the graph Q of order 11 and the graph Q' of order 17 in Section `sec:beyond`, with matrices for the 66 graphs in `thm:Q`(d) and a program for the matroid bound. It has its own README.

The folder `census` holds the programs and data for Section `sec:census`, on the 580 connected graphs of order at most 10 with M < Zh. It has its own README.

## Programs from enhanced-zf

The folder `enhanced-zf` holds copies of the Schur forcing programs in [hunnellm/enhanced-zf](https://github.com/hunnellm/enhanced-zf). They are unchanged, except that `zhat_schur.py` is the Schur forcing part of `zhat_sage.py` cut out without edits (input handling, Z, Zhat and `ZhatS`).

    cd enhanced-zf
    gcc -O2 -o hyb hyb.c
    gcc -O2 -I/usr/include/x86_64-linux-gnu/nauty -o schf schf.c -lnauty
    gcc -O2 -I/usr/include/x86_64-linux-gnu/nauty -o hybf hybf.c -lnauty

The include path is where Ubuntu puts `nauty.h`. `hybf.c` gives a warning that `MAXN` is redefined, because it includes `nauty.h` before its own `#define MAXN 16`. The warning did not change any output below.

`schf.c` is `sch.c` with a nauty memo for the cut vertex check. `hyb.c` is `sch.c` with three switches set by environment variables. `ANYU=1` allows pivot sets that contain unlooped vertices, `OC=1` adds the odd cycle rule of Lin, and `UC=1` adds a unique cover rule (a white component whose determinant is a single monomial is colored). With `OC=1` and k = 0 it computes Zh_oc(G). `hybf.c` is `hyb.c` with the nauty memo.

`satsch.py` decides the depth-k value at one loop set with a SAT solver, and `satval.py` takes the maximum over loop sets. The flag `any` allows pivot sets with unlooped vertices, and the flag `symb` decides with sympy which minors are the zero polynomial or a single monomial. With both flags they follow the definition in the paper.

    python3 satval.py 2 any,symb 'HFzf~z{'

`zhat_schur.py` gives `Z`, `Zhat` and `ZhatS(G, depth, oddcycle, uniquecover, anyU, backend)` in Python or Sage. It compiles `hyb.c` from the same folder when gcc is available and uses its own Python port otherwise.

## How the programs differ from schur.tex

At depth 1 every program here follows the definition of a Schur configuration in the paper. At depth k >= 2, `sch.c`, `schf.c`, `hyb.c`, `hybf.c` and `zhat_schur.py` differ from the definition of a depth-k configuration in two ways.

First, they pivot only on connected sets of looped vertices, unless `ANYU=1` is set. The paper allows any connected set of at most k vertices. For example, an edge with an unlooped end is always a pivot set with ν = 1, and the proof of `prop:ocdeep` pivots on such an edge when the cycle is a triangle.

Second, they decide only the small cases of admissibility: a single vertex (its loop), a pair with an unlooped vertex (ν = 1), and π({y}; z, t) when zt is not an edge. Every other minor gets a free status, even when it is the zero polynomial or a single monomial.

Both differences can only raise the value, so at depth k >= 2 these programs give an upper bound for Zh_S^(k)(G). For K_{3,3,3} at depth 2 they give 7, while the paper and `deep.py` give 6. The unique cover rule of `hyb.c` is not in the paper. `deep.py`, `generic.py`, the scripts in `F/`, and `satsch.py` with `any symb` follow the paper.

## Which program checks which statement

| Statement in schur.tex | Command | Output |
|---|---|---|
| Z(G_0) = Zh(G_0) = 4, and each loop configuration with loops at v_3, v_4, v_5, v_7 and possibly at other vertices has zero forcing number 4 (`prop:G0`) | `python3 check_searches.py` | 8 lines that start with `ok` |
| the sets {v_1, v_2, v_4} and {v_1, v_4, v_6} for A / a_33 (`ex:G0`) | the same run | |
| the loop configuration of G_0 with every vertex looped has zero forcing number 4, and Zh_oc(G_0) = 4 (`sec:oddcycles`) | the same run | |
| Zh_S(G_0) = 3 (`prop:G0`, `sec:oddcycles`) | `echo HCQebjK \| ./zh` | `HCQebjK 3` |
| Zh_S(K_{3,3,3}) >= 7 (`prop:strict` with m = 1) | `echo 'HFzf~z{' \| ./zh` | `HFzf~z{ 7` |
| Zh_S^(2)(K_{3,3,3}) = 6 (`prop:strict` with m = 1) | `python3 deep.py 'HFzf~z{' 2` | `HFzf~z{ depth 2 value 6` |
| Zh_oc(K_{3,3,3}) = 6 (`sec:oddcycles`) | `echo 'HFzf~z{' \| OC=1 enhanced-zf/hyb 0 nocut` | `HFzf~z{ 9 7 6 0 0` |
| the proof of `prop:F`, and no complex matrix with graph F has rank 4 by `cor:tritest`(a) | `cd F; python3 check_F.py SINGULAR` | 17 lines that start with `ok`, then the running time |
| `lem:Qloops`, `prop:Q` and `thm:Q` | `cd Q; python3 check_Q.py` | 15 lines that start with `ok` |
| the matroid bound gives M(Q) <= 5 (after `thm:Q`) | `cd Q; python3 matroid.py` | 3 lines that start with `ok` |
| the test in `cor:tritest`(a) gives M(Q) <= 5 (after `thm:Q`) | `census/groebner.py`, see `Q/README.md` | `"unit": true` |
| `prop:Qprime` | `cd Q; python3 check_Qprime.py` | 9 lines that start with `ok` |
| `prop:family`, the computation about Q' and the matrices for small m | `cd Q; python3 check_family.py` | 8 lines that start with `ok` |
| Zh_S(Q) = 5 (`prop:Q`) | `echo 'JCOf?wytVw?' \| ./zh` | `JCOf?wytVw? 5` |
| `thm:realcomplexsmall`, `thm:threeclasses` and the counts after them (`sec:census`) | `cd census; python3 check.py` | 12 lines that start with `ok` |
| the comparison with `thm:Q`(a) to (c) at the end of `sec:census` | `cd census; python3 compare.py` | 5 lines that start with `ok` |
| the matroid bound for the 580 graphs at the end of `sec:census` | `cd census; python3 matroids.py check` | 1 line that starts with `ok` |

Except for the bound Zh(G_0) >= 4 in `prop:G0`, `prop:Q`, `thm:Q`, `prop:Qprime`, the step about Q' in `prop:family` and Section `sec:census`, the paper proves all of these statements by hand, so the programs are a second check. It also quotes the Gröbner basis for F in `check_F.py`, which gives another proof that no complex matrix with graph F has rank 4. The results in Section `sec:census` depend on computation, and so do parts of the proofs of `prop:Q`, `thm:Q`, `prop:Qprime` and `prop:family` and the statements about Q after `thm:Q`.

The C programs give some of these values too. `echo HCQebjK | OC=1 enhanced-zf/hyb 0 nocut` prints `HCQebjK 9 4 4 0 0` (Zh and Zh_oc of G_0 are both 4), and `echo 'H{S{iSf' | ./sch 1 nocut` prints `H{S{iSf 9 5 5 0 0` (Zh and Zh_S of F are both 5).

Earlier versions of the paper had an example with the graph E_1 of order 8, which is still in the table of values below. They used exhaustive searches for G_0 and E_1, and more computation for F, namely the 65 loop configurations with zero forcing number 5 and an admissible depth-8 configuration found with a SAT solver. The programs for F are still in the folder `F`, but the paper no longer refers to them. Earlier versions also used a graph of order 10 as G_0, with graph6 string `ICpelwG?G`. The graph G_0 of the paper is now `HCQebjK`.

## Values to test against

| graph | graph6 | Zh | depth 1 | depth 2 |
|---|---|---|---|---|
| K_{3,3,3} | `HFzf~z{` | 7 | 7 | 6 |
| F | `H{S{iSf` | 5 | 5 | 5 |
| G_0 | `HCQebjK` | 4 | 3 | |
| Q | `JCOf?wytVw?` | 6 | 5 | |
| Q' | `PCOf?wytVw?I?S@D_aoIN@Pw` | 10 | | 8 |
| E_1 | `G}iA@?` | 2 | 2 | |
| older G_0, of order 10 | `ICpelwG?G` | 4 | 3 | |

The generic configuration of F has forcing number 5, 5, 4, 4 at depths 1 to 4.
