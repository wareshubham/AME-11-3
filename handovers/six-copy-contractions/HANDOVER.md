# Search for a rational contradiction in connected six-copy contractions

This test directly targets unrestricted AME(11,3). It asks for a weighted sum of local dimension identities and exact five-site marginal equations equal to a nonzero constant. It uses six ket and six bra copies with two additional wires outside a four-index antisymmetrizer. The cubic-layer search fits an auxiliary table; it does not impose these six-wire identities. The earlier contraction job at 37bd523 used four wires. Check main and open handovers for results before pickup.

Register against the repository version containing search.py below. Use the CPU of the 64 GB machine, one process, 16 GiB address-space limit, 40 minutes wall time, and at most 30000 generated equations. Use the default seed 113006. Save the revision, command, stdout, stderr, exit status and peak RSS in a fresh output directory. The deterministic PRNG samples relative permutations on two to five site types and the distinguished site's permutation. Include connected six-wire patterns. This is a bounded refutation search, not an exhaustive feasibility test.

A row inserts the signed sum over permutations of four out of six ket labels at one site, multiplied on the left by a fixed local permutation. Any four qutrit indices antisymmetrize to zero. Whenever a ket and bra share at least six sites, use the exact marginal I/3^(11-m) on their other 11-m sites to splice their wires and remove them. Remove all such pairs. Sort the sites after taking a common site average. Independent global reindexing of kets and bras, and complex conjugation after taking real parts, preserve the unknowns. The local dimension identities remain valid without any physical permutation-symmetry assumption on the state. A row with no unknowns and a nonzero constant is a candidate contradiction. Any rational linear combination with that property is equally decisive.

Local commands from the repository root:

    out=$(mktemp -d)
    job=handovers/six-copy-contractions/search.py
    git rev-parse HEAD > "$out/revision.txt"
    sha256sum "$job" > "$out/hash.txt"
    OPENBLAS_NUM_THREADS=1 python -B "$job" --control
    /usr/bin/time -v -o "$out/resources" timeout -k 15s 2400s prlimit --as=17179869184 python -uB "$job" --rows 30000 --out "$out/return.json" > "$out/stdout" 2> "$out/stderr"
    rc=$?; echo "$rc" > "$out/exit"

If a candidate is saved, rerun with --verify on that file. Independently expand its original signed permutations using a separate implementation, verify every coefficient and the remaining constant exactly, and audit each contraction before declaring nonexistence. The replay in the driver only checks arithmetic with its own conventions. A clean run without a certificate, a timeout, truncation, or an out-of-memory result is inconclusive. Retain logs for such returns; do not treat them as evidence of a construction. A reduced cloud smoke run checks plumbing only.

The first 96 independent random backgrounds (seed 113006) gave 18 nonzero rows and 18 pivots. To increase overlap, alternate independent rows with families of rows through a shared full diagram. For each family sample two to five site types, a common eleven-site background, and distinguish each type in turn. At the distinguished site antisymmetrize four of the six ket labels, retaining the other two. Relabel the diagram to put the chosen quartet first. Use all 15 quartets, in seeded order. Every such row includes the original diagram before cancellations. Use both generic site permutations and permutations close to a common one. Record nonzero, constant-bearing and unreduced six-wire row counts together with pivots. Register a second 96-row cloud plumbing check under one minute and 1 GiB before local pickup.
