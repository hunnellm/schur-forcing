# Schur forcing code

Programs that compute the Schur forcing number Zh_S(G) and its depth-k version Zh_S^(k)(G), written for the computer checks in `schur.tex` (Overleaf project "Schur forcing"). Graphs are given in graph6 format, and vertex labels are the graph6 labels, numbered from 0.

## Requirements

- Python 3 with `networkx`, `sympy` and `python-sat` (`python3 -m pip install networkx sympy python-sat`)
- a C compiler
- Singular, for the Gröbner basis scripts in `F/` (`pip install passagemath-singular`, or `apt install singular` on Ubuntu)
- nauty, only for `enhanced-zf/schf.c` and `enhanced-zf/hybf.c` (`apt install nauty libnauty-dev` on Ubuntu)

## Programs

`deep.py` computes Zh_S^(k)(G) over admissible configurations with a SAT solver. It follows the definition of depth-k Schur forcing in the paper, with any connected set of at most k vertices as a pivot set. Use it for every depth k >= 2.

    python3 deep.py 'HFzf~z{' 2

`zh.c` (with `sf.h`) computes Zh_S(G), that is, depth 1. It reads one graph per line.

    gcc -O2 -o zh zh.c
    echo HEhbtjk | ./zh

`schur_check.py` computes Zh(G) and Zh_S(G) in plain Python. It shares no code with the C programs and is slower, so it is best used as a check.

    python3 schur_check.py HCQebjK

`sch.c` computes Zh(G) and a depth-k value, and it tests the cut vertex formula unless `nocut` is given. The output is the graph, its order, Zh, the depth-k value, whether there is a cut vertex, and whether the formula fails. For k >= 2 it does not impose admissibility, so its value is only an upper bound for Zh_S^(k)(G). It is the same file as `sch.c` in hunnellm/enhanced-zf.

    gcc -O2 -o sch sch.c
    echo HCQebjK | ./sch 1 nocut

`generic.py` gives the forcing number of the generic configuration (every vertex looped, every minor that is not the zero polynomial nonzero) at depths 1 to kmax. It imports `deep.py`.

    python3 generic.py HEhbtjk 4

The folder `F` holds the checks for the graph F of order 9 in Proposition `prop:F`. It has its own README.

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

First, they pivot only on connected sets of looped vertices, unless `ANYU=1` is set. The paper allows any connected set of at most k vertices. For example, an edge with an unlooped end is always a pivot set with ν = 1, and the proof of `prop:k333` pivots on such an edge.

Second, they decide only the small cases of admissibility: a single vertex (its loop), a pair with an unlooped vertex (ν = 1), and π({y}; z, t) when zt is not an edge. Every other minor gets a free status, even when it is the zero polynomial or a single monomial.

Both differences can only raise the value, so at depth k >= 2 these programs give an upper bound for Zh_S^(k)(G). For K_{3,3,3} at depth 2 they give 7, while the paper and `deep.py` give 6. The unique cover rule of `hyb.c` is not in the paper. `deep.py`, `generic.py`, the scripts in `F/`, and `satsch.py` with `any symb` follow the paper.

## Which program checks which statement

| Statement in schur.tex | Command | Output |
|---|---|---|
| Zh_S(G_0) = 3, for G_0 = `GCpelw` with a pendant path at vertex 4 (after `cor:oc`) | `echo 'ICpelwG?G' \| ./zh` | `ICpelwG?G 3` |
| Zh_oc(G_0) = 4 (after `cor:oc`) | `echo 'ICpelwG?G' \| OC=1 enhanced-zf/hyb 0 nocut` | `ICpelwG?G 10 4 4 0 0` |
| Zh_S(K_{3,3,3}) = 7 (`prop:k333`) | `echo 'HFzf~z{' \| ./zh` | `HFzf~z{ 7` |
| Zh_S^(k)(K_{3,3,3}) = 6 for k >= 2 (`prop:k333`) | `python3 deep.py 'HFzf~z{' 2` | `HFzf~z{ depth 2 value 6` |
| Zh_oc(K_{3,3,3}) = 6 (`sec:oddcycles`) | `echo 'HFzf~z{' \| OC=1 enhanced-zf/hyb 0 nocut` | `HFzf~z{ 9 7 6 0 0` |
| the proof of `prop:F`, and no complex matrix with graph F has rank 4 by `cor:tritest`(a) | `cd F; python3 check_F.py SINGULAR` | every line starts with `ok` |
| Z = 5 for 65 loop configurations of F, and no complex matrix with graph F has rank 4 (`prop:F`) | `cd F; python3 h9gb.py SINGULAR 60` | `loop sets with Z = 5: 65`, then `... (Groebner basis is 1): 65` |
| Zh(F) = 5 (`prop:F`) | `echo HEhbtjk \| ./sch 1 nocut` | `HEhbtjk 9 5 5 0 0` |
| an admissible depth-8 configuration of F has value 5 (`prop:F`) | `cd F; python3 h9sat.py 8; python3 h9verify.py` | three `h9cfg_8_*.json` files, each with `value 5` and `all statuses admissible: True` |

## Values to test against

| graph | graph6 | Zh | depth 1 | depth 2 |
|---|---|---|---|---|
| K_{3,3,3} | `HFzf~z{` | 7 | 7 | 6 |
| F | `HEhbtjk` | 5 | 5 | 5 |
| G_0 | `ICpelwG?G` | 4 | 3 | |
| order 9 example | `HCQebjK` | 4 | 3 | |

The generic configuration of F has forcing number 5, 5, 4, 4 at depths 1 to 4.
