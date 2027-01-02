import unittest
from verify_audit import verify


class AuditTests(unittest.TestCase):
    def test_standard_subsets(self):
        for result in ("depends on axioms: [propext]", "does not depend on any axioms",
                       "depends on axioms: [propext, Classical.choice, Quot.sound]"):
            self.assertEqual(verify("#print axioms A", "'A' " + result), 1)

    def test_reject(self):
        good = "'A' depends on axioms: [propext]"
        for output in ("", good + "\\n" + good, good.replace("A", "B"),
                       good.replace("propext", "propext, sorryAx"), good + "x",
                       good.replace("propext", "Quot.sound, Quot.sound")):
            with self.assertRaises(ValueError):
                verify("#print axioms A", output)
