from copy import deepcopy
from itertools import product
import unittest

from evaluator.exact import verify as verify_eisenstein
from research.exact_algebraic import verify


ROTATED_GHZ = {
    "sites": 3, "dimension": 3,
    "minimal_polynomial": [-1, 0, 2], "isolating_interval": ["2/3", "3/4"],
    "amplitudes": {
        "000": [[0, 1], []], "100": [[0, 1], []],
        "011": [[0, -1], []], "111": [[0, 1], []], "222": [[], [1]],
    },
}


class AlgebraicCertificateTests(unittest.TestCase):
    def test_rotated_qutrit_ghz_with_non_eisenstein_amplitudes(self):
        self.assertEqual(verify(ROTATED_GHZ), {"certified": True, "cut_count": 3, "norm_squared": ["3"]})

    def test_perturbing_one_sign_breaks_a_marginal(self):
        candidate = deepcopy(ROTATED_GHZ)
        candidate["amplitudes"]["100"] = [[0, -1], []]
        result = verify(candidate)
        self.assertFalse(result["certified"])
        self.assertEqual(result["failed_cut"], [0])

    def test_agrees_with_eisenstein_verifier_on_four_qutrit_ame(self):
        labels = [f"{a}{b}{(a+b)%3}{(a+2*b)%3}" for a, b in product(range(3), repeat=2)]
        eisenstein = {label: (1, 0) for label in labels}
        eisenstein["0000"] = (0, 1)
        amplitudes = {label: [[1], []] for label in labels}
        amplitudes["0000"] = [["-1/2"], [0, "1/2"]]
        candidate = {"sites": 4, "dimension": 3, "minimal_polynomial": [-3, 0, 1],
                     "isolating_interval": [1, 2], "amplitudes": amplitudes}
        self.assertEqual(verify_eisenstein(eisenstein, 4, 3)["cut_count"], 6)
        self.assertEqual(verify(candidate), {"certified": True, "cut_count": 6, "norm_squared": ["9"]})

    def test_rejects_reducible_polynomial_and_ambiguous_interval(self):
        with self.assertRaisesRegex(ValueError, "irreducible"):
            verify(dict(ROTATED_GHZ, minimal_polynomial=[-1, 0, 1]))
        with self.assertRaisesRegex(ValueError, "exactly one"):
            verify(dict(ROTATED_GHZ, isolating_interval=[-1, 1]))
