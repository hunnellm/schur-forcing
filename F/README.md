# Checks for the graph F in schur.tex (2026-12-19)

F is the graph `H{S{iSf` of order 9 (K_3 square K_3 plus an edge), called H_9 in the older notes. The name changed because schur.tex uses H_n for Lin's blowups. The vertex v_i of schur.tex is vertex i - 1 of the string, and v_1, ..., v_9 are read row by row in the grid. Earlier versions used the string `HEhbtjk` of geng, in which v_1, ..., v_9 are the vertices 0, 3, 7, 4, 6, 2, 8, 1, 5.

`check_F.py` checks the proof by hand that no complex symmetric matrix with graph F has rank 4 and that Zh_S^(k)(F) = 5 for every k. It uses the labels v_1, ..., v_9 of the paper and only the Python standard library. The configuration in that proof has every vertex looped, nu(W) = 1 only when W is a single vertex, and pi(U; z, t) = 1 unless it is the zero polynomial. The program computes the neighborhoods from the definition for every pivot set, compares them with the 21 sets in the proof, and checks each step. It also confirms by brute force that no set of 4 vertices colors F. The run takes less than a second.

    python3 check_F.py

`check_F.py SINGULAR` also runs the test of `cor:tritest`(a) with B = {v_1, ..., v_5}. This is one Groebner basis, with the diagonal entries as variables, so it covers every loop set at once. The same test on K_3 square K_3, which has matrices of rank 4, is run as a control. Both together take about 4 seconds.

The programs below are the earlier checks. They reach the same conclusions one loop set at a time and with a SAT solver, and the proof in the paper no longer needs them.

`h9gb.py SINGULAR TIMEOUT` finds the 65 loop sets with zero forcing number 5 and, for each, computes a Groebner basis over Q of the bordered 5 x 5 minors with every variable inverted. The basis is 1 in all 65 cases (slowest 1.0 s), so no complex symmetric matrix with graph F has rank at most 4. As a control, `h9gb_control.py SINGULAR TIMEOUT R` (K_3 square K_3) and `h9gb_control.py SINGULAR TIMEOUT C` (the circulant C_9(1,3)) run the same computation on two graphs that have matrices of rank 4. With every vertex looped the basis is not 1 for either graph. SINGULAR is the path of the Singular program (pip package passagemath-singular).

`h9sat.py 8` uses a SAT solver (pip package python-sat) to find an admissible depth-8 configuration with no forcing set of size 4. It succeeds for the loop sets {0,4,5,6}, {0,2,4,5,6,7} and all nine vertices, in the labels of the string. It writes each configuration to a JSON file.

`h9verify.py` rebuilds the rows from those files, checks by brute force that the least forcing set has size 5, and checks that every status is admissible (a sample of 250 minors per file is recomputed with sympy).

`zs.c` is a separate program for depth 1. Compile it with `gcc -O2 -o zs zs.c`. Then `./zs b n u1 w1 u2 w2 ...` (the graph of order n with edges u1w1, u2w2, ...) says whether some Schur configuration needs more than b vertices. It gave Zh_S = 3 for G_0 (`HCQebjK`) and for the graph of order 10 that earlier versions of the paper called G_0 (`ICpelwG?G`).
