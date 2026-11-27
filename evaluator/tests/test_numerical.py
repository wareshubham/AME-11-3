import unittest
import numpy as np
from evaluator.numerical import evaluate

class NumericalTests(unittest.TestCase):
    def test_bell(self):
        r=evaluate(np.eye(3).ravel(),n=2)
        self.assertLess(r["max_defect"],1e-25)
        self.assertFalse(r["certified"])
    def test_product(self):
        r=evaluate([1]+[0]*8,n=2)
        self.assertAlmostEqual(r["max_defect"],2)
    def test_bad_input(self):
        with self.assertRaises(ValueError): evaluate([0]*9,n=2)
