# Exact Weyl twirls of six-site marginal projectors

Let \(\psi\) be any normalized pure AME(11,3) state. For each six-site set \(D\), let \(Q_D=243\,\rho_D\otimes I_{D^c}\) be the lifted marginal projector. It is an orthogonal projector, with \(Q_D\psi=\psi\), by the flat Schmidt spectrum across the cut. Define the normalized parent Hamiltonian
\[
H=\frac1{462}\sum_{|D|=6}(I-Q_D).
\]

For a set of sites \(E\), let \(W_E\) range over the \(8^{|E|}\) tensor-product Weyls whose support is exactly \(E\), uniformly, ignoring scalar phases. Then
\[
\mathbb E_{W_E} W_E^\dagger Q_D W_E
=\frac I3+\left(-\frac18\right)^{|D\cap E|}
\left(Q_D-\frac I3\right).
\tag{1}
\]
The identity holds at the operator level for every pair of labeled sets \(D,E\).

## Proof of the twirl identity

For one site \(i\), the average conjugation over all nine Weyls is the depolarizing map \(\mathcal D_i\), which replaces that site by \(I_i/3\) tensored with the partial trace on all other sites. Removing the identity conjugation gives the nonidentity average \((9\mathcal D_i-\mathrm{id})/8\). For \(i\in D\), five-site maximal mixing gives
\[
\mathcal D_i(Q_D)=\frac{I_i}{3}\otimes243\,\rho_{D\setminus\{i\}}
                   \otimes I_{D^c}=\frac I3.
\]
Thus the nonidentity average acts on \(Q_D-I/3\) by multiplication by \(-1/8\). At a site outside \(D\) it acts as the identity. These single-site maps commute, which gives (1). Equivalently, the only nonidentity Weyl coefficients of \(Q_D\) have exact support \(D\). On any nonidentity single-site Weyl, the sum of the nine conjugation phases is zero, so omitting the identity phase gives the factor \(-1/8\) directly.

In particular, at any \(i\in D\) the nine conjugated orthogonal projectors sum to \(3I\). This exact identity uses the partial trace structure in addition to the ranks and pair overlaps studied in the repository's overlapping-projector analysis.

## Energy under exact-support Weyl errors

Taking the expectation of (1) in \(\psi\) gives an exact error-averaged parent energy depending only on the error weight \(e=|E|\):
\[
\mathbb E_{W_E}\langle W_E\psi,H W_E\psi\rangle
=\frac23\left(
1-\frac{1}{462}
\sum_{t=0}^{e}
  \binom{e}{t}\binom{11-e}{6-t}
  \left(-\frac18\right)^t\right),
\]
where out-of-range binomial coefficients are zero. The binomial factors count precisely the sets \(D\) with \(|D\cap E|=t\). In particular, for any one-site error location the fraction of six-sets containing it is \(6/11\), and the averaged energy is \((6/11)(3/4)=9/22\). The eight error vectors at the site are orthonormal and orthogonal to \(\psi\) by the one-site marginal. The variational principle therefore yields
\[
\min_{\substack{\phi\perp\psi\\\|\phi\|=1}}\langle\phi,H\phi\rangle
\le \frac9{22}.
\]
If the parent ground state is unique, this bounds its spectral gap. The twirl and energy constraints apply to any pure AME(11,3), regardless of its support, encoding, or symmetry.
