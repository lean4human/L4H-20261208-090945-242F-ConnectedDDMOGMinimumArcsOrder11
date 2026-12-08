-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import DDMOGOrder11.Connected

open scoped BigOperators
open D5.S3.Combinatorics.EdgeLabeling

private theorem label_iff (D : Digraph (Fin 11)) (f : Fin 11 → ℤ) :
    DDMOGOrder11.IsDDMLabeling D f ↔ AceskaLortRippergerSparsest14.IsDDMLabeling D f := by
  classical
  constructor
  · rintro ⟨hb, k, hk⟩
    have hsum : 0 < ∑ v, f v := by
      apply Finset.sum_pos _ Finset.univ_nonempty
      intro v _
      have hv := (hb.mapsTo (Set.mem_univ v)).1
      omega
    have hbalance : (∑ v, f v * DDMOGOrder11.weight D f v) = 0 := by
      simp only [DDMOGOrder11.weight, Set.mem_ofPred_eq, mul_sub, Finset.mul_sum,
        Finset.sum_sub_distrib]
      apply sub_eq_zero.mpr
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split <;> simp [mul_comm]
    simp only [hk, ← Finset.sum_mul] at hbalance
    have hk0 : k = 0 := (Int.mul_eq_zero.mp hbalance).resolve_left (ne_of_gt hsum)
    refine ⟨?_, 0, fun v => (hk v).trans hk0⟩
    simpa only [AceskaLortRippergerSparsest14.IsConsecutiveLabeling, Fintype.card_fin,
      Nat.cast_ofNat] using hb
  · rintro ⟨hb, k, hk⟩
    refine ⟨?_, (k : ℤ), hk⟩
    simpa only [AceskaLortRippergerSparsest14.IsConsecutiveLabeling, Fintype.card_fin,
      Nat.cast_ofNat] using hb

/-- The companion data for Proposition 3.2, in zero-based vertex coordinates. -/
private def paperArcs11 : Finset (Fin 11 × Fin 11) :=
  {(0, 3), (0, 5), (1, 2), (1, 7), (2, 8), (3, 5), (4, 3), (4, 5), (5, 9),
    (6, 2), (6, 7), (7, 8), (8, 10), (9, 0), (9, 4), (10, 1), (10, 6)}

private theorem paper_minimum_attained :
    17 ∈ DDMOGOrder11.arcCounts (fun G => ∀ v, ∃ u, G.Adj v u) := by
  let D : Digraph (Fin 11) := ⟨fun u v => (u, v) ∈ paperArcs11⟩
  let f : Fin 11 → ℤ := fun v => (v.val : ℤ) + 1
  have ho : Std.Asymm D.Adj := by
    apply asymm_def.mpr
    change ∀ u v : Fin 11, (u, v) ∈ paperArcs11 → (v, u) ∉ paperArcs11
    decide +kernel
  have hn : ∀ v : Fin 11, ∃ u, (v, u) ∈ paperArcs11 ∨ (u, v) ∈ paperArcs11 := by
    decide +kernel
  have hb : Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 11) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v _
      change 1 ≤ (v.val : ℤ) + 1 ∧ (v.val : ℤ) + 1 ≤ 11
      omega
    · intro u _ v _ huv
      apply Fin.ext
      change (u.val : ℤ) + 1 = (v.val : ℤ) + 1 at huv
      omega
    · intro k hk
      change 1 ≤ k ∧ k ≤ 11 at hk
      refine ⟨⟨(k - 1).toNat, by omega⟩, Set.mem_univ _, ?_⟩
      change ((k - 1).toNat : ℤ) + 1 = k
      omega
  have hz : ∀ v : Fin 11,
      (∑ u : Fin 11, if (u, v) ∈ paperArcs11 then f u else 0) -
        (∑ u : Fin 11, if (v, u) ∈ paperArcs11 then f u else 0) = 0 := by
    decide +kernel
  refine ⟨D, f, ho, ?_, ⟨hb, 0, ?_⟩, ?_⟩
  · intro v
    obtain ⟨u, hu⟩ := hn v
    exact ⟨u, (DDMOGSparsest24.underlying_adj_iff ho v u).mpr hu⟩
  · intro v
    classical
    have heq (u w : Fin 11) : D.Adj u w ↔ (u, w) ∈ paperArcs11 := Iff.rfl
    simp only [DDMOGOrder11.weight, Set.mem_ofPred_eq, heq]
    exact hz v
  · classical
    unfold DDMOGOrder11.arcCount
    rw [Fintype.card_subtype]
    change (Finset.univ.filter (fun e => e ∈ paperArcs11)).card = 17
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨?_, paper_minimum_attained, ?_⟩
  · simpa only [DDMOGOrder11.arcCounts, DDMOGOrder11.arcCount,
      AceskaLortRippergerSparsest14.edgeCount, label_iff] using
      DDMOGOrder11.connectedArcCounts11_isLeast
  · rintro m ⟨D, f, ho, hn, hf, rfl⟩
    have hdegree (v : Fin 11) : 0 < D.toSimpleGraphInclusive.degree v :=
      (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr (hn v)
    have h := (DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount D f ho
      ((label_iff D f).mp hf) hdegree).1
    simp only [Fintype.card_fin] at h
    change 17 ≤ AceskaLortRippergerSparsest14.edgeCount D
    omega
