import unittest
from evaluator.exact import verify, mul, conj
from research.weight_enumerators.baseline import sectors

class ExactTests(unittest.TestCase):
    def test_bell(self):
        self.assertTrue(verify({"00":[1,0],"11":[0,1],"22":[-1,-1]},n=2)["certified"])
    def test_product(self):
        self.assertFalse(verify({"00":[1,0]},n=2)["certified"])
    def test_ghz(self):
        self.assertTrue(verify({"000":[1,0],"111":[1,0],"222":[1,0]},n=3)["certified"])
    def test_ring(self):
        self.assertEqual(mul((0,1),conj((0,1))),(1,0))
    def test_sectors(self):
        a=sectors()
        self.assertEqual(a[:6],[1,0,0,0,0,0])
        self.assertEqual(sum(a),3**11)
