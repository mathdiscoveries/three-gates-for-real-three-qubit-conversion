# Exact conversion on a line

The proof uses one endpoint of the line as a reference. One gate can reduce the difference between its two eigenvalues to any prescribed smaller value. Once the eigenvalues agree, the rest of the problem is to map at most two orthonormal vectors in four dimensions to another such list. This leaves enough freedom to preserve orientation.

## Scope and prior results

[Perdomo, Castaneda and Vogeler](https://arxiv.org/pdf/2201.03724v1#page=2) give four CZs for real preparation and three when Cayley's hyperdeterminant is nonnegative. Their conjecture concerns the source \(|000\rangle\). The [Open Quantum Problems note led by Jean-Philippe Bruneton](https://openquantumproblems.com/research/real-three-qubit-states-three-cz.pdf) already gives the exact preparation count, the word \(01,12,01\) with seven free angles and the zero-correlation criterion for at most two. It explains why the hyperdeterminant sign does not govern the count and gives the examples \(W\) and \(N=(|000\rangle-|011\rangle-|101\rangle-|110\rangle)/2\) requiring three (Lemmas 1–3, Theorems 4–5, Corollary 6 and §§6–7). Its §7 leaves the triangle open and §9 explicitly sets arbitrary-source conversion aside.

[Žnidarič, Giraud and Georgeot](https://arxiv.org/pdf/0711.4021#page=3) use general complex local unitaries. They give three CNOTs for preparation and route conversions through GHZ, reaching it in at most two from each side by making a marginal maximally mixed and using their GHZ classification. This gives four for conversion. [Grigoryan, Gomez and Agaian](https://www.mdpi.com/2078-2489/16/8/689) discuss real conversion by controlled plane rotations. Their §7, Example 8, uses seven rotations with a sign correction discussed there, and §8 estimates seven CNOTs for a three-qubit heap transform. We count individual CZs with local rotations only. The result here concerns real endpoints and leaves the unrestricted complex endpoint problem separate.

Use the definitions in the statement. Throughout, \(A,B,C\) name tensor factors without any physical swaps. A local rotation \(U\) on A sends \(M_A\) to \(M_A U^t\). An operation on BC multiplies \(M_A\) on the left.

## 1. Two-qubit operations with zero, one and two CZs

Write \(D=\operatorname{diag}(1,1,1,-1)\), \(K=\{R(s)\otimes R(t)\}\), and use the inner product \(\langle L,M\rangle=\operatorname{tr}(L^t M)/4\) on real four-by-four matrices. We give a synthesis proof of the two-CZ factorization of \(SO(4)\) (see also [Wei and Di, §III](https://arxiv.org/pdf/1203.0722#page=2), with CNOT, which is CZ conjugated by \(R(\pi/4)\) on the target). We need its one-CZ counterpart as well.

Use juxtaposition in the next display for tensor products. Put
\[
 (P_1,P_2,P_3)=(JI,ZJ,XJ),\qquad
 (Q_1,Q_2,Q_3)=(IJ,JZ,JX),\qquad P=P_1,\quad Q=Q_1.
\]
These form an orthonormal basis of the skew matrices. Within each triple the squares are \(-I_4\), the product of successive terms in cyclic order is the third, and reversal changes the sign. The two triples commute with each other. All of this follows from \(JZ=X,\ ZX=-J,\ XJ=Z\) and anticommutation of distinct factors. Conjugation by \(D\) takes \(P_1\) to \(Q_2\) and \(Q_1\) to \(P_2\), hence interchanges the two spans. Conjugation by a member of \(SO(4)\) preserves each span. Indeed the bracket with any skew matrix preserves each, so the same holds for conjugation by its exponential, and plane rotations generate \(SO(4)\) by Givens elimination. Every orthogonal determinant-minus-one matrix therefore interchanges the spans.

Conjugation by \(\exp(sP_i)\) fixes the Q triple and turns the other two P coordinates through \(2s\) about axis \(i\), by the multiplication rules. The Q version holds independently. In particular \(K\) rotates the two equators perpendicular to \(P,Q\) independently. Also the orthogonal matrices commuting with both \(P,Q\) are precisely \(K\). They preserve the two-dimensional eigenspaces of the symmetric involution \(PQ\) (its trace is zero). On the space with eigenvalue \(\epsilon=\pm1\) we have \(Q=-\epsilon P\), and commuting with the quarter-turn \(P\) forces a planar rotation. Both rotations are obtained independently with angles \(s-\epsilon t\) by \(\exp(sP+tQ)\).

For \(G\in SO(4)\) construct \(K_l D K_m D\) having the same conjugation action on \(P,Q\) as \(G\). In fact
\[
 D\exp(sP+tQ)D=\exp(sQ_2+tP_2).
\]
In the P triple choose \(2t\) as the polar angle of \(GPG^t\) from \(P_1\), then use the first local angle \(\alpha\) of \(K_l\) to turn the resulting vector to its desired azimuth. Explicitly, the three coordinates are
\[
 (\cos 2t,\ \sin 2t\sin 2\alpha,\ -\sin 2t\cos 2\alpha).
\]
In the Q triple use \(2s\) and the second local angle in the same formula. At a pole any azimuth works. The remaining right factor commutes with \(P,Q\), giving
\[
 SO(4)=K D K D K. \tag{1}
\]
To recover its angles, use the two planar rotations above, or reshape \(R(s)\otimes R(t)\) into a rank-one outer product of vectorized factors. Simultaneous negation leaves the tensor product unchanged.

Similarly, for \(\det O=-1\) and \(O\) orthogonal,
\[
 O\in K D K
 \quad\Longleftrightarrow\quad
 \langle Q,OPO^t\rangle=\langle P,OQO^t\rangle=0. \tag{2}
\]
Indeed \(D\) sends the axes to the two equators. Conversely if the images lie on those equators, a left factor in \(K\) after \(D\) gives exactly those images, leaving a commuting right factor.

## 2. Matching an endpoint

The eigenvalues of \(\rho_A\) are \((1\pm r_A)/2\) since the trace is one. If \(r_A(x)=r_A(y)\), diagonalize both matrices in decreasing order by rotations \(V_x,V_y\), flipping an eigenvector if needed. In \(M_A(w)V_w\) the columns are orthogonal and their respective lengths coincide for the two states. Divide the nonzero columns by their lengths. Complete each resulting list to an oriented orthonormal frame \(H_w\), reversing an unused column if necessary. There are always at least two unused columns. Thus
\[
 M_A(y)=H_y H_x^t M_A(x)V_x V_y^t .
\]
Use \(V_y V_x^t\) on A and (1) on BC. This works for rank one and for equal eigenvalues. Conversely the spectrum on A cannot change when all CZs are on BC. This proves the repeated-edge criterion, including the use of exactly two CZ slots.

Now \(\rho_A=(I+a_1Z+a_2X)/2\), so \(r_A=|a|\). For unit \(n\) choose \(U_n=R(t)\) with \((\cos 2t,-\sin 2t)=n\). Its conjugations \(U_n^t Z U_n,U_n^t X U_n\) have coefficient vectors \(n,Jn\) in the basis \(Z,X\). The CZ on AB fixes \(Z_A\) and conjugates \(X_A\) to \(X_A Z_B\). Consequently after \(U_n,U_m\) and that CZ the two components on A are
\[
 a^t n,\qquad (Jn)^t T m. \tag{3}
\]
Rotations on C commute past the gate. For fixed \(n\) the second component ranges from minus to plus \(\|T^t Jn\|\). Thus the largest squared length is the largest eigenvalue in Theorem 1. Zero is attainable by choosing \(n\perp a,\ m\perp T^t Jn\), with any unit choice for a zero constraint. Continuity on the connected product of circles gives every intermediate length. Alternatively, for the main construction with \(b=r_A(y)\le |a|\), take
\[
 n=\frac b{|a|}e+\sqrt{1-b^2/|a|^2}\,Je,\qquad e=a/|a|,
 \qquad m\perp T^t Jn. \tag{4}
\]
If \(a=0\) take any \(n\). The new radius is \(b\). For \(b>|a|\) within the attainable interval, take a maximizing eigenvector \(n\) and set the projection of \(m\) on \(T^t Jn\) to give second component \(\sqrt{b^2-(a^t n)^2}\).

After the first CZ, matching the radius is necessary and sufficient by the repeated-edge criterion. This proves the exact spectral test. If the source has smaller radius, synthesize in the opposite direction by (4) and invert every gate in reverse order. This proves the bound for every line and every pair without any free reflection. The construction uses only planar rotations, even for a source obtained from another by a sign flip on one qubit.

## 3. Shorter conversions

### Local equivalence and signs

The eight numbers \(z_s/\sqrt8\) for all sign triples are coordinates in the tensor product eigenbasis of the three Y operators. Opposite triples give conjugates. The weights \(p_s=|z_s|^2/4\) on the four selected triples sum to one. The three correlations are \(\sum_s s_i s_k p_s\). Together with the sum these determine the weights by the four-by-four Hadamard matrix (its rows are orthogonal). A product of rotations of angles \(t_i\) multiplies \(z_s\) by \(\exp(-\mathrm i\sum_i s_i t_i)\). The selected four rows \(s\) sum to zero and any three are independent. Therefore if all four weights are positive, three desired phases can be matched exactly by solving a real linear system for any lifts, and equality of \(F\) gives the fourth. If some weights vanish, simply match the at most three supported rows. This proves the local test including signs.

For example take \(x\) from the distance-two example. Its unnormalized vector has \(F=40272+2304\mathrm i\). Applying \(Z\) on all three qubits conjugates \(F\) while preserving all \(E\)'s, marginal determinants and Cayley's hyperdeterminant. For the last fact, the determinant pencil of the two slices changes by replacing its second variable by its negative, preserving the discriminant. Thus that list of real invariants alone misses an orientation. Even a single \(Z_i\) reverses each incident signed correlation.

### A prescribed single gate

A one-CZ word on BC is exactly an A rotation together with \(O\in KDK\) on BC, so equality of the two A spectra is necessary. For \(r=1\) the A factor separates. For the other two factors any two real unit vectors in \(\mathbb R^4\) can be joined by exactly one CZ with rotations. Indeed the two-by-two coefficient matrix is, up to left and right rotations, \(\operatorname{diag}(\cos h,\sin h)\) by signed singular value decomposition (move determinant signs into the diagonal). For forms with angles \(h,k\), first rotate the first qubit by \(k\), apply CNOT from first to second, then rotate the first by \(-h\). Immediately after CNOT the two columns are \(\cos k\,(\cos h,\sin h)^t\) and \(\sin k\,(-\sin h,\cos h)^t\), proving the assertion. Use the CZ conjugation in §1.

For \(r<1\) the two normalized columns form an ordered orthonormal pair. In diagonal coordinates a matching rotation on A must preserve the diagonal density. When \(r>0\) it is \(\pm I\), and the minus sign can instead be put into \(O\), since \(-I_4\in K\). For \(r=0\) it is arbitrary. Thus the block on the first two frame vectors must be \(I\) or respectively any \(R(u)\), with the latter compensated by the A rotation. Equivalently, writing \(L=\operatorname{diag}(\sqrt{(1+r)/2},\sqrt{(1-r)/2})\), the required relation is \(R(u)L R(u)^t=L\). Orthogonality and determinant \(-1\) require a reflection \(R(v)Z\) on the complement. This is a block parameter of a two-qubit matrix, never a local gate. Now (2) proves the stated test.

For clarity, set \(W=\operatorname{diag}(R(u),R(v)Z)\). In the frame coordinates \(H_x^t P H_x\) is a P combination, with diagonal blocks multiples of \(J\) and lower-left block \(B\) in \(\operatorname{span}(I,J)\). For \(H_x^t Q H_x\) the corresponding span is \(\operatorname{span}(Z,X)\). These assertions follow by listing the six matrices in §1. Conjugation by \(W\) keeps the first diagonal block, negates the second and replaces the lower-left block by
\[
 R(v) Z B R(-u)=
 \begin{cases}
 R(v+u) Z B &\text{in the P case},\\
 R(v-u) Z B &\text{in the Q case}.
 \end{cases}
\]
The upper-right block follows by skew symmetry. Taking inner products against \(H_y^t Q H_y,H_y^t P H_y\) gives the two claimed affine equations. When \(r=0\) the two angles vary independently. Otherwise they agree. In either case solve a linear system for each required two-vector and accept precisely if the affine solution set meets the unit circle. For a point check norm one, for a line check distance at most one, and for the whole plane accept. Inconsistent systems fail. The coefficients of each equation can be read off at angles \(0,\pi,\pi/2\). This handles all degeneracies and proves independence of the chosen completions.

### Two distinct gates

Collect all rotations before the first gate on AB, commuting those on C past it. Modulo an overall sign absorbed later, the two rotations on AB are precisely the choices \(U_n,U_m\). The remaining one-CZ conversion on BC must preserve the new radius on A, giving (3) with squared length \(b^2=r_A(y)^2\). The one-gate test is necessary and sufficient for the remaining step, so the test in Theorem 2 is exact.

Suppose no repeated edge works. In particular \(b\ne |a|\). If \(T\ne0\), vary \(n\) on one circle. For \(w=T^tJn\ne0\), set \(h=b^2-(a^t n)^2\). Discard \(h\notin[0,|w|^2]\). Otherwise the only possibilities are
\[
 m=(\pm\sqrt h\, w\ \pm\sqrt{|w|^2-h}\, Jw)/|w|^2
\]
with independent signs. The kernel case \(w=0\) occurs at at most two \(n\)'s. There require \(h=0\) and vary \(m\) on one circle. If \(T=0\), solve \((a^t n)^2=b^2\) first. There are finitely many solutions, since \(a=0=b\) is excluded, and again at most \(m\) remains free.

For algebraic data use \(((1-t^2),2t)/(1+t^2)\) and the missed point \((-1,0)\) for any remaining circle. All operations including half angles, diagonalization, frame completion by projecting coordinate vectors and the affine tests use arithmetic, square roots and sign branches. For example a half angle for \(n\ne(-1,0)\) has cosine \(c=\sqrt{(1+n_1)/2}\) and sine \(-n_2/(2c)\), otherwise take \(R(\pi/2)\). One can remove radicals in reverse order in sign tests by writing polynomials as \(f+g\sqrt h\) using \((\sqrt h)^2=h\), after tracking denominator signs. For opposite signs compare \(f^2\) to \(g^2 h\), retaining zero cases. Identically zero polynomials have constant sign zero. The remaining finite polynomial list has constant signs between successive real roots, so root isolation, testing roots themselves and one sample in each complementary interval suffice. This is a decision criterion without numerical tolerances.

## 4. Preparation words and sharpness

We recall the argument of Theorem 4 of the [Open Quantum Problems note](https://openquantumproblems.com/research/real-three-qubit-states-three-cz.pdf) to make the order and sign details explicit. Each \(E_{ik}\) is unchanged by local rotations. It is \(-2\) times the sum of the two slice determinants at the remaining qubit \(j\), by expanding \(Y\otimes Y=-J\otimes J\). After \(ij,jk\) starting from a product, each slice at \(j\) is a product immediately after the second CZ, since \(k\) was separate before it. Thus \(E_{ik}=0\). At most one gate or a repeated edge also leaves a factor separate, giving a zero incident correlation.

Conversely if \(E_{ik}=0\), the determinant form \(\det(u M_0+v M_1)\) of the slices at \(j\) is traceless. Choose orthonormal axes on which it vanishes by taking the sum and difference of orthonormal eigenvectors divided by \(\sqrt2\), adjusting one sign for orientation. This also works for the zero form. Rotate \(j\) accordingly. The slices are now \(b_l c(t_l)^t\), with \(c(t)=(\cos t,\sin t)^t\), choosing \(b_l=0,t_l=0\) for a zero slice. Prepare \(\sum_l b_l\otimes |l\rangle_j\) with one \(ij\) gate by §3, and initialize \(k\) at \(c((t_0-t_1)/2)\). Gate \(jk\) followed by \(R((t_0+t_1)/2)\) on \(k\) makes the two conditional factors \(c(t_0),c(t_1)\). Undo the rotation on \(j\).

For any third pair, undo one CZ from the target after a suitable single rotation. If this pair contains \(j\), conjugating \(Y_iY_k\) by that CZ gives \(Y_i Z_j Y_k\). Rotate \(j\). For the remaining pair \(ik\) the conjugate is \(X_i X_k\). Rotate \(i\). In both cases the new correlation has form \(p\cos 2t+q\sin 2t\), since \(R^t ZR=\cos(2t)Z-\sin(2t)X\) and \(R^t XR=\cos(2t)X+\sin(2t)Z\). Take the double-angle vector perpendicular to \((p,q)\), arbitrarily if both vanish. The first two gates now suffice for this intermediate target. Reverse the undoing step. If the first two pairs coincide, the state before the last gate has one qubit separate and can already be prepared with one CZ. Hence the whole output has some zero correlation. Since \(E_{ik}(W)=2/3\) for every pair, this excludes \(W\). There are \(3\cdot2\cdot3=18\) universal words, proving Theorem 3.

If a circuit \(U\) of cost at most two takes \(x\) to \(y\), then \(z=U|000\rangle\) has some \(E_{ik}=0\). For unit vectors, the expectation of an operator of norm one changes by at most twice the Euclidean distance, by expanding the difference in the two arguments. Thus
\[
 2/3\le 2\|W-z\|\le 2(\|W-y\|+\|x-|000\rangle\|).
\]
This proves the distance-three region and sharpness.

Finally use \(A,B,C=2,1,0\) for the displayed distance-two example. Gates \(AB,BC\) give exactly \(y\). The marginal determinants, multiplied by \(204^2\), are respectively \((320,272,80)\) and \((3924,9044,8784)\). Every one-gate circuit preserves one such determinant. The strict mismatches persist nearby. To see that the two-gate image contains a neighborhood, vary three initial rotations, two on AB after the first gate, and two on BC after the second. At zero angles pull back the seven derivatives by the inverse CZ word. With \(v=(1,2,\ldots,8)^t\), the radial column and the derivatives, scaled by \(\sqrt{204}\), are the following operators applied to \(v\), in order:
\[
 III,\ JII,\ IJI,\ IIJ,\ JZI,\ ZJI,\ ZJZ,\ IZJ.
\]
Their determinant is \(-37235712\) by integer elimination. Hence the seven derivatives span the sphere tangent space. The map sending (source, angles) to (source, output) has invertible differential by its block triangular form. The inverse function theorem proves the assertion for pairs. Thus neither distance two nor distance three describes almost all pairs. The two-gate preparation obstruction at a product source is compatible with full rank elsewhere.

## Verification scope

The companion script checks algebraic identities and the witnesses exactly, then synthesizes actual rotation and CZ lists numerically and compares signed vectors. The continuous arguments above prove the theorems. The script does not use numerical search to certify nonexistence or implement a general algebraic root isolation package.

