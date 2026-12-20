# Checks for the graph F in schur.tex (2026-12-19)

F is the graph HEhbtjk of order 9 (K_3 square K_3 plus an edge), called H_9 in the older notes. The name changed because schur.tex uses H_n for Lin's blowups. In schur.tex the vertices v_1, ..., v_9 are the geng labels 0, 3, 7, 4, 6, 2, 8, 1, 5, read row by row in the grid.

`h9gb.py SINGULAR TIMEOUT` finds the 65 loop sets with zero forcing number 5 and, for each, computes a Groebner basis over Q of the bordered 5 x 5 minors with every variable inverted. The basis is 1 in all 65 cases (slowest 1.0 s), so no complex symmetric matrix with graph F has rank at most 4. As a control, `h9gb_control.py SINGULAR TIMEOUT R` (K_3 square K_3) and `h9gb_control.py SINGULAR TIMEOUT C` (the circulant C_9(1,3)) run the same computation on two graphs that have matrices of rank 4. With every vertex looped the basis is not 1 for either graph. SINGULAR is the path of the Singular program (pip package passagemath-singular).

`h9sat.py 8` uses a SAT solver (pip package python-sat) to find an admissible depth-8 configuration with no forcing set of size 4. It succeeds for the loop sets {0,2,6,8}, {0,1,2,6,7,8} and all nine vertices, in geng labels. It writes each configuration to a JSON file.

`h9verify.py` rebuilds the rows from those files, checks by brute force that the least forcing set has size 5, and checks that every status is admissible (a sample of 250 minors per file is recomputed with sympy).

`zs.c` is a separate program for depth 1. Compile it with `gcc -O2 -o zs zs.c`. Then `./zs b n u1 w1 u2 w2 ...` (the graph of order n with edges u1w1, u2w2, ...) says whether some Schur configuration needs more than b vertices. It gave Zh_S(G_0) = 3 and Zh_S(HCQebjK) = 3.
