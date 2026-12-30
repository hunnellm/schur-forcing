# Checks for the graphs Q, Q' and Q'_m in schur.tex

Q is the graph `JCOf?wytVw?` of order 11 in Section `sec:beyond` of `schur.tex`. It has M = Zh_S = 5 and Zh = Z = 6, and none of the other bounds listed in `thm:Q` gives M <= 5. In the paper v_i is vertex i - 1 of the graph6 string.

`check_Q.py` checks `lem:Qloops`, `prop:Q` and `thm:Q`. It uses the labels v_1, ..., v_11 of the paper and only the Python standard library, and it shares no code with the other programs in this repository. It prints 15 lines that start with `ok` and takes about 15 seconds.

    python3 check_Q.py

For `prop:Q` it goes through all 2,048 loop sets. For the four loop sets that need 6 vertices with the loop rule, it goes through all statuses at the pivot v_9. For `thm:Q`(a) to (c) it uses the loop set in which every vertex is looped.

- (a) is the loop rule together with the rule that colors a white component C when det A[C] is a monomial.
- (b) is the inertia game Z_q of Butler, Grout and Hall with q = 2 and the loop rule.
- (c) is one elimination, or two in a row, of a looped vertex or of an edge with an unlooped end. An entry of the reduced matrix whose minor has more than one monomial is taken both as zero and as nonzero, and then the rules in (a) are used.

`neighbors.jsonl` is for (d). For each of the 66 graphs H of the form Q - v, Q - e or Q + e, it has the graph6 string `g` and an integer matrix V and signs D such that V^T D V has graph H and nullity at least 5. The rows of `V` in the file are the columns of the matrix V in the paper. For Q - v the remaining vertices keep their order. The matrices were found with `census/matrices.py`, and `check_Q.py` checks them exactly.

`census/methods.c` is a second program for (a) to (c). It was written separately from `check_Q.py`, and it gives the same answers.

    cd ../census
    gcc -O3 -o methods methods.c
    echo 'JCOf?wytVw? 5' | ./methods 1
    echo 'JCOf?wytVw? 5' | ./methods 2

The first run prints `JCOf?wytVw? 5 1 0,1,2,3,4,5,6,7,8,9,10`, so one elimination settles every loop set except the one in which every vertex is looped. The second prints `JCOf?wytVw? 5 >=1 0,1,2,3,4,5,6,7,8,9,10`, so (a), (b) and (c) together do not settle that loop set.

## The matroid bound

`matroid.py` checks the statement after `thm:Q` that the matroid bound of Deaett (American Mathematical Monthly 127, 2020) gives M(Q) <= 5. For each of the four loop sets in the proof of `prop:Q` it asks a SAT solver for a matroid of rank 5 on the vertices of Q in which the zero set of every row is a flat. There is none. The question is asked in two ways that share no code. As a control, the program finds a matroid of rank 2 for K_{3,3,3} and checks it, so the bound is only 7 there. It needs `python-sat`, prints 3 lines that start with `ok` and takes about 10 seconds.

    python3 matroid.py

## The Gröbner basis test

`census/groebner.py` does the test of `cor:tritest`(a) for Q. The output has `"unit": true`, so no complex symmetric matrix with graph Q has nullity 6. It needs Singular and takes about a second.

    cd ../census
    echo 'JCOf?wytVw?' > /tmp/Q.txt
    python3 groebner.py SINGULAR /tmp/Q.txt /tmp/Q.jsonl
    cat /tmp/Q.jsonl

## The graph Q'

Q' is the graph `PCOf?wytVw?I?S@D_aoIN@Pw` of order 17 in `prop:Qprime`. It is built from Q and K_{3,3,3} by identifying the triangle v_6 v_8 v_10 of Q with a triangle of K_{3,3,3}. In the paper v_i is vertex i - 1 of the graph6 string.

`check_Qprime.py` checks `prop:Qprime`. It prints 9 lines that start with `ok`. The first eight take about 15 seconds, and the last one takes about five minutes.

    python3 check_Qprime.py

- The matrices for M(Q') >= 8, for the matroid bound, and for the 17 graphs Q' - v are checked with exact arithmetic. The matrices for Q - v are the ones in `neighbors.jsonl`.
- The values Z(Q') = Zh(Q') = 10 are checked by brute force.
- Zh_S^(2)(Q') = 8 comes from `../deep.py`, which needs `networkx` and `python-sat`.
- For the methods in `thm:Q`(a) to (c) it runs `../census/methods.c` on the loop set {v_1, ..., v_11}, with q = 4 in (b).

## The family Q'_m

For m >= 1, Q'_m is the graph in `prop:family`. It consists of m copies of Q', and v_1, v_4, v_11 of each copy except the last are the vertices v_12, v_14, v_16 of the next copy. It has order 14m + 3.

`check_family.py` checks what the proof of `prop:family` takes from a computation, and its matrices for small m. It prints 8 lines that start with `ok` and takes a few seconds. It needs `networkx` and `python-sat`.

    python3 check_family.py

- The SAT computation is about Q' alone. It shows that in every admissible depth-2 configuration of Q' the vertices v_12, v_14, v_16 and five others color every vertex, without a force from z through U for which v_1, v_4 or v_11 is in U + z. Two controls fail, as they should.
- For m <= 4 the matrices for M(Q'_m) >= 5m + 3 and for the matroid bound are checked with exact arithmetic. For m <= 2 this is also done for every Q'_m - v.
