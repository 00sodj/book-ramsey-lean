# A symmetric Hadamard matrix of order 652

**Result.** There is an integer matrix \(H\) of order \(652=4\cdot163\) with entries in \(\{-1,1\}\), \(H^T=H\), and \(HH^T=652I\). The [full matrix](H652.txt) is supplied as one sign per character. This note specifies it using 486 ternary digits, gives the algebraic verification and derives \(R(K_{2,163},K_{2,164})=652\).

The order \(4\cdot163\) is listed in Table 5 of [Đoković, Kotsireas, Kumar, Ó Catháin and Seberry](https://arxiv.org/pdf/2612.12658#page=10). The block arrangement was motivated by [Kumar's symmetric form of the Yamada–Kiyasu construction](https://github.com/vatskishan03/Hadamard/blob/main/symmetric/YAMADA_KIYASU.md). Theorem 13 in the [survey](https://arxiv.org/pdf/2612.12658#page=5) uses a prime power \(q\) and produces order \(4(q+2)\). Here the putative \(q=161=7\cdot23\) is composite with two distinct prime factors. The two correlation identities below provide the required inputs directly. No priority claim is made.

## Six short functions

Put \(G=(\mathbb Z/3\mathbb Z)^4\). Use the coordinate number \(27i+9j+3k+l\), starting at zero. In order, the functions \(a,b,c,d,e,f\) are as follows. Each sign has its usual numerical value, and 0 has value zero.

    +000-+0+-0-0--++0+00-++0-+-0-0--0000--0-0++0++00000+0+00-000-0-+00++0000-0-++0-+0
    0000+-0-+0-0+++-0+00--+0+++0-0--0000+-0+0-+0+-00000+0-00-000-0--00+-0000+0-++0+-0
    0++++-++-+--+-0-00+00+00-0++-0-00-00+00-+-0-0-0000000-+-000000-+000+000--0-000+++
    0+++00+00+0-0000-0+-000-000+0-00+-+-00-0+00-00++--+0-0+-0--+0+00++00--+-0-000-00+
    ----00-00-0+0000-0-+000-000-0+00+++-00-0-00+00++-++0-0-+0+-+0+00++00--++0-000+00-
    +0000000000000-0--0-+0-+0-000-0++0--0++000-0-0++--+-+000+-+++-00---0-+-00-0---000

The search restricted each function to be constant on the orbits of the order-five map
\[
(i,j,k,l)\longmapsto(-l,i-l,j-l,k-l).
\]
The proof can check the displayed functions without reproducing the search.

In each of \((a,d),(b,e),(c,f)\), exactly one function is nonzero at each point. The four functions \(a,b,d,e\) are even. The sums of the six functions, in the original order, are \(1,0,0,0,-1,-9\). For a function \(u\) write \(C_u(t)=\sum_x u(x)u(x+t)\). Direct evaluation at the 81 shifts gives
\[
 C_a+C_b+2C_c=163\delta_0-2\mathbf1,\qquad
 C_d+C_e+2C_f=163\delta_0.
\]
These finite checks are proved by kernel reduction in §Case163 of [Symmetric652.lean](Symmetric652.lean).

## The four-coordinate blocks

The following table gives a four-by-four matrix on each line. Spaces separate rows. The names in this note follow the [independent verifier](verify652.py).

    B   ---- -+-+ --++ -++-
    C   -+-- -+++ --+- +++-
    P   +000 000- 00-0 0-00
    F   00+0 0-00 +000 000+
    Q   0-0- -0-0 0-0+ -0+0
    D   +000 000+ 00-0 0+00
    E   00+0 0+00 +000 000-
    R   0-0+ -0+0 0+0+ +0+0

In the Lean source, \(F\) and \(Q\) in this table are called **Y false** and **Z false**. The other names agree.

Number the four coordinates \(i,j\) from 0 to 3, and write \(\epsilon_i=(-1)^i\). For functions \(u,v,w\) on \(G\), define
\[
 T(X,Y,Z;u,v,w)_{(i,x),(j,y)}
 =X_{ij}u(y-x)+Y_{ij}v(y-x)+Z_{ij}w(\epsilon_i(y-x)).
\]
Take \(U=T(P,F,Q;a,b,c)\) and \(V=T(D,E,R;d,e,f)\). Both are symmetric. Indeed all six coefficient matrices are symmetric, and the nonzero entries of \(Q,R\) connect indices of opposite parity. The support conditions ensure that each position in \(U,V\) contains one zero and one sign.

For each of the two triples of coefficient matrices, multiplication of the four-by-four tables verifies
\[
 XX^T=YY^T=I_4,\qquad ZZ^T=2I_4,\qquad
 ST^T+TS^T=0
\]
for distinct members \(S,T\) of the triple. Also, \(XZ^T\) and \(YZ^T\) vanish at pairs of indices of the same parity. In the inner product of two rows, the \(u,v\) cross terms cancel by evenness. The cross terms involving \(w\) vanish at indices of equal parity. At opposite parities the two appearances of \(w\) are reversals, so exchanging the two factors in the correlation gives equal sums with opposite coefficients. The terms involving \(w\) twice use \(ZZ^T\) and the fact that a function and its reversal have the same autocorrelation. Consequently the row product is
\[
 [i=j]\,(C_u+C_v+2C_w)(x-y).
\]
With \(J=J_{81}\) the all-ones matrix, this gives \(UU^T=163I_{324}-2I_4\otimes J\) and \(VV^T=163I_{324}\).

## Attaching the border

Let \(L_{i,(j,y)}=C_{ij}\). Number the four border positions first. Then list the two copies of the 324 positions in order of their four-coordinate index followed by their coordinate in \(G\). The matrix is
\[
 H=\begin{pmatrix}
 B&L&L\\
 L^T&U+V&U-V\\
 L^T&U-V&U+V
 \end{pmatrix}.
\]
It is symmetric and has only sign entries. The first four rows are orthogonal with norm squared \(4+2\cdot81\cdot4=652\), since both \(B\) and \(C\) are Hadamard. The interaction of the border with either lower block reduces to \(BC+2CP^T=0\) by the sums of \(a,b,c\). For the lower blocks, \(L^TL=4I_4\otimes J\) and
\[
 L^TL+2UU^T+2VV^T=652I_{324},\qquad
 L^TL+2UU^T-2VV^T=0 .
\]
This proves the result.

An independent check in [Rows652.lean](Rows652.lean) uses only 652 explicitly encoded rows. Its proof of the Hamming-distance formula works with ten-bit lanes, since \(2^{10}\equiv1\pmod{1023}\) and \(652<1023\). Every one of the 212,226 pairs of distinct rows has distance 326.

## An ordinary Ramsey number

The following is the adjacent-size result of Lortz and Mengersen, as summarized [here](https://hexagonmath.org/pdf/2612.04604v1#page=2). [Ordinary652.lean](Ordinary652.lean) proves the implications used here.

**Lower bound.** In a symmetric Hadamard matrix of order \(4k\), negate the entire matrix if necessary so that the corner entry is \(-1\). Multiply each row and corresponding column by the sign in that row of the first column. Delete the first position. The resulting symmetric matrix \(A\) has row sums 1 and off-diagonal row products \(-1\). Colour negative entries red and positive entries blue, ignoring the diagonal. On a pair \(i,j\), four times the number of common neighbours of sign \(s\) is
\[
 4k-2+2s-(1+sA_{ij})\bigl(2+s(A_{ii}+A_{jj})\bigr).
\]
The subtracted term is nonnegative. Thus red has at most \(k-1\) and blue at most \(k\) common neighbours.

**Upper bound.** Suppose that a colouring of \(N=4k\) vertices satisfies these two caps. Let \(S\) have red entries \(-1\), blue entries \(1\), and zero diagonal. Write \(r_i=\sum_j S_{ij}\), \(G=SS^T\), and \(t_i=1\) if \(r_i\equiv1\bmod 4\), otherwise \(t_i=-1\). Each \(r_i\) is odd. Expanding the common-neighbour counts gives, for \(i\ne j\),
\[
 G_{ij}\le -|r_i+r_j-2-2S_{ij}|\le -1-t_i t_j.
\]
The last inequality holds because equal residues give an absolute value at least 2. Summing, including \(G_{ii}=N-1\), yields
\[
 N\le \sum_i r_i^2=\sum_{i,j}G_{ij}\le N-\left(\sum_i t_i\right)^2.
\]
All inequalities are equalities. Every row sum is \(1\) or \(-1\), both occur, and \(G_{ij}=-1-t_it_j\) off the diagonal. A vertex with row sum \(-1\) has \(2k-1>0\) blue neighbours. For such a blue edge the absolute value bound is at least 4, contradicting the equality. Taking \(k=163\) proves the claimed Ramsey number.

The file [Red651.txt](Red651.txt) records the lower-bound colouring, with 1 for a red edge and 0 on the diagonal. Unordered pairs of centres are tested regardless of the colour between them.

## Reproduction

Use Lean 4.36.0 and Python 3.10 or newer. In this directory run **lake exe cache get Symmetric652.lean Rows652.lean** followed by **python check.py**. The checker verifies the digests, recreates the data, compiles each proof with warnings as errors, runs leanchecker and checks the reported axioms. Use **python check.py --data-only** for a quick independent numerical check. The latter mode skips Lean.