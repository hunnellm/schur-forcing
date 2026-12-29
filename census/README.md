# Graphs of order 9 and 10 with M < Zh

Programs and data for Section `sec:census` of `schur.tex`. Among the connected graphs of order at most 10 there are 580 with M < Zh, 5 of order 9 and 575 of order 10. For all of them Z = Zh = M + 1. The values of Z, Zh and M for every connected graph of order 9 and 10 are in [hunnellm/minrank-census](https://github.com/hunnellm/minrank-census).

`check.py` checks the data in this folder. It checks the integer matrices exactly, builds the 82 configurations again and checks them by brute force, and counts the graphs in each class of `thm:threeclasses`. It prints 12 lines that start with `ok` and takes about a minute. It does not repeat the Gröbner bases, the SAT computations or the odd cycle numbers.

    python3 check.py

`compare.py` checks the comparison with the methods in `thm:Q`(a) to (c) at the end of the section. A single elimination for each loop set gives M for the 498 graphs in classes (a) and (b), and none of the methods gives M for the 82 graphs in class (c). It compiles `methods.c`, prints 5 lines that start with `ok` and takes about 15 seconds.

    python3 compare.py

`matroids.py` applies the matroid bound of Deaett to the 580 graphs. The bound is explained in `../Q/matroid.py`. It gives M for the 488 graphs in class (a) of `thm:threeclasses` and for none of the others. The first command checks this in `matroids.jsonl`, and the other two make the file again in about a minute.

    python3 matroids.py check
    awk '{print $1, $3}' graphs.txt > zh.txt
    python3 matroids.py zh.txt matroids.jsonl

`methods.c` can also be used by itself. It reads lines with a graph6 string and a number d, and it says how many loop sets are left for which the methods do not show that the nullity is at most d. The comment at the top of the file explains the two modes and the output. With a list of looped vertices as a second argument it looks only at that loop set. It works up to order 17, and `Q/check_Qprime.py` uses it for the graph Q'.

## Data

- `graphs.txt`: graph6 string, Z, Zh, M and the method that settled M in the census. The strings are those of minrank-census, except for four graphs in the paper, where v_i is vertex i - 1 of the string. These are F (`H{S{iSf`, in minrank-census `HEhbtjk`), J_1 (`HCQebnK`, `HCQeeXu`), J_2 (`HCQefNK`, `HCQeeZe`) and the graph in `fig:realcomplex` (`IBY|vNwv_`, `ICzvbp}xo`).
- `matrices.jsonl`: for each graph an integer matrix V and signs D such that V^T D V has the graph and nullity M. The rows of `V` in the file are the columns of the matrix V in the paper.
- `groebner.jsonl`: the test of `cor:tritest`(a). `unit` is true if 1 is in the ideal, so that no complex symmetric matrix with the graph has nullity Z. This holds for every graph except `IBY|vNwv_`, the graph in `fig:realcomplex`.
- `depth.jsonl`: the least depth at which Schur forcing gives M, or null if this is not 1 or 2.
- `oddcycle.txt`: the output of `enhanced-zf/hyb.c`. The fourth column is Zh_oc.
- `matroids.jsonl`: the output of `matroids.py`. `loops` is null if the matroid bound shows that M < Zh, and otherwise it is a loop set for which the bound fails.
- `everydepth.jsonl.gz`: for each of the other 82 graphs an admissible configuration of depth n - 1 with forcing number Zh. `L` is the loop set. Among the minors that are neither zero nor a monomial, `nu` lists the principal ones with status 1 and `pi` lists the others with status 0.

## Making the data again

The programs need `networkx` and `python-sat`, and `groebner.py` needs Singular. Run them in this folder. With two processes all of it takes about five minutes.

    cut -d' ' -f1 graphs.txt > list.txt
    awk '{print $1, $3}' graphs.txt > zh.txt
    awk '{print $1, $4}' graphs.txt > m.txt
    python3 groebner.py SINGULAR list.txt groebner.jsonl
    python3 matrices.py m.txt matrices.jsonl
    python3 depth.py zh.txt depth.jsonl 2 2
    OC=1 ../enhanced-zf/hyb 0 nocut < list.txt > oddcycle.txt

`python3 everydepth.py LIST everydepth.jsonl 2` finds the 82 configurations, where LIST has a line with the graph6 string and Zh for each graph with depth null in `depth.jsonl`.

`zforcing.c` computes Z and Zh by brute force. It reads lines that start with a graph6 string, Z and Zh, such as `graphs.txt` or the files in minrank-census, and reports the lines that disagree.

    gcc -O3 -o zforcing zforcing.c
    ./zforcing < graphs.txt
