import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.SetTheory.Cardinal.Finite

/- The marked partition and tuple definitions follow TrureTuring (Apache-2.0),
   D5/S3/Combinatorics/Partitions/DesignatedSummands.lean at
   83f09341cbb0bcc9a12ebf34cc5329ef751faf20. -/

/-- A partition with one designated occurrence of each part size present. -/
def YaqubiMirzavaziri63.MarkedPartition (m : ℕ) :=
  Σ p : m.Partition, (i : p.parts.toFinset) → Fin (p.parts.count i.1)

/-- Ordered marked partitions of total size `m`, with empty components allowed. -/
def YaqubiMirzavaziri63.MarkedTuple (k m : ℕ) :=
  Σ sizes : (Finset.range k).finsuppAntidiag m,
    (i : Finset.range k) → YaqubiMirzavaziri63.MarkedPartition (sizes.1 i.1)

/-- The count `A_k(m)` of Definition 2.1. -/
noncomputable def YaqubiMirzavaziri63.A (k m : ℕ) : ℕ :=
  Nat.card (YaqubiMirzavaziri63.MarkedTuple k m)

/-- Yaqubi–Mirzavaziri, arXiv:2611.05623v2, Conjecture 6.3. -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 3 ^ 5 ∣ YaqubiMirzavaziri63.A 6 (12 * n + 10)) ∧
  (∃ n : ℕ, ¬ 3 ^ 6 ∣ YaqubiMirzavaziri63.A 6 (12 * n + 10))
