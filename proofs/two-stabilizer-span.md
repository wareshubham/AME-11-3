# A fidelity gap for the span of any two stabilizer states

For any hypothetical AME(11,3) vector psi and any two pure eleven-qutrit
stabilizer states A,B, the probability t that psi projects into their
span is at most 35/36. The two states need not share a stabilizer basis.
In particular the exact stabilizer rank of psi is at least three.

Each maximal stabilizer label space contains a nonidentity label of weight
at most five by Danielsen's classification. The three eigenvalues of such
a Pauli have equal probabilities in psi. Thus every stabilizer-state
squared overlap with psi is at most 1/3. This immediately covers identical
rays and bounds t by 2/3 for orthogonal A,B.

For nonorthogonal distinct states, let s=|<A|B>| and m be the dimension
of the intersection of their stabilizer label spaces. Shared labels have
the same eigenvalue on the two states, since otherwise they are orthogonal.
Expanding their rank-one projectors as normalized sums of the stabilizer
Paulis, trace orthogonality retains exactly the 3^m common labels, with
matching phases. Hence s^2=3^(m-11). If s>1/3 then m>=10, so the span
lies in a common rank-ten sector.

For completeness, an AME assigns mass at most 2/3 to any rank-ten sector.
A low-weight stabilizer inside the sector generators' span bounds the mass
by 1/3. Otherwise all four logical Pauli directions on its one encoded
qutrit have low-weight representatives, by extending the generators to
maximal commuting groups in turn. In the normalized projection of psi
onto the sector, purity gives squared expectation moduli summing to one
across the four directions. Choose one with modulus at least 1/2. Its
low-weight representative commutes with the sector projector. For sector
mass u>0 the vanishing total expectation and the complementary contribution
of modulus at most 1-u imply u/2 <= 1-u, hence u<=2/3.

It remains to handle 0<s<=1/3. For t>0 let sigma=a A+b B be the normalized
projection of psi into their span (state vector notation). Put
T=|a|^2+|b|^2 and c=2 Re(conj(a)b<A|B>), so T+c=1 and c>=-sT.
Choose a low-weight Pauli P from A's stabilizer, phased to fix A, and a
low-weight Pauli R from B's stabilizer, phased to fix B. A shared label
would give expectation one in sigma. Otherwise <B|P|B>=<A|R|A>=0:
a Pauli outside a maximal stabilizer label space fails to commute with
some stabilizer and carries its state to an orthogonal eigenspace.
Consequently the two expectations in sigma are real and equal respectively
to |a|^2+c and |b|^2+c. Their sum is 1+c >= (1-2s)/(1-s) >= 1/2.
In either case there is a low-weight phased Pauli whose real part H has
expectation at least 1/4 in sigma and zero in psi.

The spectrum of H lies in {-1/2,1}, so its expectation difference is at
most (3/2) times the trace distance between the two pure states. This
follows by shifting and rescaling H into an effect between zero and I.
Their trace distance is sqrt(1-|<psi|sigma>|^2)=sqrt(1-t).
Thus 1/4 <= (3/2)sqrt(1-t), implying t<=35/36. This bound is
conservative. Three-state superpositions are not settled by this proof.
Independent review pending.
[Danielsen, section VI](https://www.codetables.de/larsed/gf9selfdual.pdf)
