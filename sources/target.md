# Three controlled-Z gates suffice for exact conversion between any two real three-qubit states

## Source and scope

The conjectured obstruction in Perdomo, Castaneda and Vogeler, [*Preparation of 3-qubit states*, arXiv:2201.03724v1, §1, p. 2](https://arxiv.org/pdf/2201.03724v1#page=2), verbatim, is

> there exist real 3-qubit states that cannot be prepared using only local real gates and fewer than four controlled-Z gates.

This says that some real unit vector requires at least four controlled-Z gates from \(|000\rangle\) with arbitrary orthogonal one-qubit gates. The [Open Quantum Problems note led by Jean-Philippe Bruneton](https://openquantumproblems.com/research/real-three-qubit-states-three-cz.pdf), Theorems 4–5 and Corollary 6, already refutes this and gives the exact preparation cost. The main question here is the separate **arbitrary-source conversion** problem with rotations only.

## Model

Use the computational basis \(|b_2b_1b_0\rangle\) in increasing binary order. States are vectors in \(S^7=\{x\in\mathbb R^8:x^t x=1\}\). For distinct labels \(i,j\in\{0,1,2\}\), \(D_{ij}=D_{ji}\) is controlled-Z (CZ), multiplying each basis vector by \((-1)^{b_i b_j}\). The only other gates are individual rotations
\[
 R(t)=R_y(2t)=\begin{pmatrix}\cos t&-\sin t\\ \sin t&\cos t\end{pmatrix},\qquad t\in\mathbb R.
\]
No reflections, ancillary systems, measurements or permutations are allowed. A word lists all CZ pairs in time order, with arbitrary rotations before, between and after them. Write \(d(x,y)\) for the least CZ count in a finite circuit taking \(x\) to \(y\) exactly, including sign, using any pairs. Use \(+\infty\) for an empty minimum.

For each qubit \(A\) let \(M_A(x)\) be the \(4\times2\) matrix with columns the two slices at \(A=0,1\), ordered by the remaining two bits. Put
\[
 \rho_A(x)=M_A(x)^tM_A(x),\qquad r_A(x)=\sqrt{1-4\det\rho_A(x)}.
\]
Tensor positions can be named \(A,B,C\) in any specified order. Use
\[
 X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad Z=\operatorname{diag}(1,-1),\quad
 J=R(\pi/2),\quad Y=\mathrm iJ,\quad E_{ik}(x)=x^tY_iY_k x .
\]

## Theorem 1. Sharp conversion bound on any line

For **every** ordered triple of distinct labels \(A,B,C\) and **every** \(x,y\in S^7\), the following words suffice under the indicated conditions.

| Condition | Word taking \(x\) to \(y\) |
|---|---|
| \(r_A(x)\ge r_A(y)\) | \(AB,BC,BC\) |
| \(r_A(x)\le r_A(y)\) | \(BC,BC,AB\) |
| \(r_A(x)=r_A(y)\) | \(BC,BC\) |

More precisely, set \(S=(Z,X)\), \(a_i=x^t S_{i,A}x\), \(T_{ij}=x^t S_{i,A}S_{j,B}x\) for \(i,j=1,2\), with \(S_{i,A}\) the \(i\)-th matrix on qubit A. Then the exact criterion for the word \(AB,BC,BC\) is
\[
 r_A(y)^2\le \lambda_{\max}\big(aa^t+J^tTT^tJ\big).
\]
For the reversed word interchange \(x,y\).

The maximum distance is three, also when only the edges of any prescribed line are allowed. With
\(W=(|001\rangle+|010\rangle+|100\rangle)/\sqrt3\),
every pair with \(\|x-|000\rangle\|_2+\|y-W\|_2<1/3\) has distance three.
Distance two also occurs on an open set, including a neighborhood of
\[
 x=(1,2,3,4,5,6,7,8)^t/\sqrt{204},\qquad
 y=(1,2,3,-4,5,6,-7,8)^t/\sqrt{204}.
\]

## Theorem 2. Exact shorter-distance tests

**Zero.** For the four sign triples \(s\in\{1,-1\}^3\) with \(\prod_i s_i=1\) define
\[
 z_s(x)=\sum_{b}x_b\prod_{i=0}^2(-\mathrm i s_i)^{b_i},\qquad F(x)=\prod_s z_s(x).
\]
Then \(d=0\) iff the three signed \(E_{ik}\) and the complex value \(F\) agree.

**One specified CZ on BC.** Require \(r_A(x)=r_A(y)=r\). If this fails reject. For \(r=1\) accept. For \(r<1\), for each input \(w=x,y\) choose a rotation \(V_w\) diagonalizing \(V_w^t\rho_A(w)V_w\) in decreasing order. Normalize the two columns of \(M_A(w)V_w\) and complete them in order to a frame \(H_w\in SO(4)\), using row order \(BC\) for both states. Put
\[
 P=J\otimes I,\qquad Q=I\otimes J,\qquad
 O(u,v)=H_y\operatorname{diag}(R(u),R(v)Z)H_x^t .
\]
Accept iff
\[
 \operatorname{tr}(Q^t O P O^t)=\operatorname{tr}(P^t O Q O^t)=0
\]
for some \(v\), with \(u=0\) when \(r>0\) and arbitrary \(u\) when \(r=0\). These are affine equations on the unit circles of \(v+u\) and \(v-u\), respectively.

**Two.** The word \(BC,BC\) works iff \(r_A(x)=r_A(y)\). For the word \(AB,BC\), use the following test with \(a,T\) from Theorem 1. Take unit two-vectors \(n,m\) satisfying
\[
 (a^tn)^2+((Jn)^tTm)^2=r_A(y)^2.
\]
Choose rotations \(U_n,U_m\) with \(U_n^t Z U_n=n_1Z+n_2X\) and likewise for \(m\). Accept iff for some such pair the one-CZ test on BC accepts
\(D_{AB}(U_n\otimes U_m\otimes I)x,y\) in ABC order.
After testing all repeated pairs, if none works, each distinct-pair test requires at most one continuous scalar parameter and finitely many algebraic branches. For real algebraic inputs these tests reduce to finite univariate real root and sign tests.

The distance is the first successful count among zero, one and two over all corresponding words, and three otherwise.

## Theorem 3. Fixed words for preparation

A length-three word prepares **every** \(y\in S^7\) from \(|000\rangle\) iff its first two pairs differ. Precisely 18 of the 27 words qualify, including all six orders using each pair once. This includes the triangle question in §7 of the cited note.
