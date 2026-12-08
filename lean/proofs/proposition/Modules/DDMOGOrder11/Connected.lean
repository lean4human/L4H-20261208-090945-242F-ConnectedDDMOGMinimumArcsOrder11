/- Adapted from The Omega Institute's DDMOGSparsest11, Apache-2.0.
   Pinned source: the-omega-institute/trureturing at 319003fd4fb142c40fd66dcc33ac1295944461b1,
   D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.lean.
   The graph reduction, search completeness and 18-arc witness are adapted
   from that source. The concrete search uses precomputed, kernel-checked pools. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Connected DDMOGs of order 11

Question 1.15 of Aceska, Lort, Ripperger and Wilcher (arXiv:2611.10196v1).
A 17-arc candidate yields signed rows with one degree-four vertex. A certified search excludes all such connected candidates. A separate 18-arc witness attains the bound.
-/


namespace DDMOGOrder11

open scoped BigOperators
open D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14 DDMOGSparsest24

namespace Rows
private abbrev Vertex := Fin 11
private abbrev Row := List ℤ
private abbrev Assignment := List (Vertex × Row)
private abbrev Pools := List (Vertex × List Row)

private def vertices : List Vertex := List.finRange 11

private theorem mem_vertices (v : Vertex) : v ∈ vertices := by
  simp [vertices]

private def entry (r : Row) (u : Vertex) : ℤ := r[u.val]?.getD 0

private def val (u : Vertex) : ℤ := (u.val : ℤ) + 1

private def Degree (vs : List Vertex) (r : Vertex → ℤ) : Nat :=
  vs.countP (fun u => r u != 0)

private def Balance (vs : List Vertex) (r : Vertex → ℤ) : ℤ :=
  (vs.map fun u => val u * r u).sum

private def signs (v u : Vertex) (k : Nat) : List ℤ :=
  if u = v ∨ k = 0 then [0] else [0, 1, -1]

/-- Fill coordinates, keeping the residual support size and weighted sum. -/
private def generate (v : Vertex) : List Vertex → Nat → ℤ → List Row
  | [], k, w => if k = 0 ∧ w = 0 then [[]] else []
  | u :: us, k, w =>
    (signs v u k).flatMap fun s =>
      (generate v us (k - if s = 0 then 0 else 1) (w - val u * s)).map (s :: ·)

private theorem generate_complete (v : Vertex) (r : Vertex → ℤ)
    (hr : ∀ u, r u = 0 ∨ r u = 1 ∨ r u = -1) (hdiag : r v = 0)
    (vs : List Vertex) :
    vs.map r ∈ generate v vs (Degree vs r) (Balance vs r) := by
  induction vs with
  | nil => simp [generate, Degree, Balance]
  | cons u us ih =>
    have hd : Degree (u :: us) r = Degree us r + (if r u = 0 then 0 else 1) := by
      by_cases h : r u = 0 <;> simp [Degree, h, Nat.add_comm]
    have hw : Balance (u :: us) r = val u * r u + Balance us r := by
      simp [Balance]
    have hsign : r u ∈ signs v u (Degree (u :: us) r) := by
      by_cases hu : u = v
      · subst u
        simp [signs, hdiag]
      · rcases hr u with hz | hp | hn
        · simp only [signs, hz]
          split <;> simp
        · simp [signs, hu, hd, hp]
        · simp [signs, hu, hd, hn]
    simp only [generate, List.mem_flatMap, List.map_cons]
    refine ⟨r u, hsign, List.mem_map.mpr ⟨us.map r, ?_, rfl⟩⟩
    rwa [hd, Nat.add_sub_cancel, hw, add_sub_cancel_left]

private def row (r : Vertex → ℤ) : Row := vertices.map r

@[simp] private theorem entry_row (r : Vertex → ℤ) (u : Vertex) : entry (row r) u = r u := by
  have h : u.val < (row r).length := by simp [row, vertices]
  rw [entry, List.getElem?_eq_getElem h]
  simp [row, vertices]

private def domain (high v : Vertex) : List Row :=
  generate v vertices (if v = high then 4 else 3) 0

private def compatible (v : Vertex) (r : Row) (u : Vertex) (s : Row) : Bool :=
  entry s v == -entry r u

private def restrict (v : Vertex) (r : Row) (ps : Pools) : Pools :=
  ps.map fun (u, options) => (u, options.filter (compatible v r u))

/-- Forward filtering against each selected row. Fuel bounds the number of remaining pools. -/
private def search : Nat → Pools → List Assignment
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, (v, options) :: rest =>
    options.flatMap fun r =>
      let remaining := restrict v r rest
      if remaining.any (fun p => p.2.isEmpty) then []
      else (search fuel remaining).map ((v, r) :: ·)

private theorem search_complete (a : Vertex → Vertex → ℤ)
    (hskew : ∀ u v, a u v = -a v u)
    (fuel : Nat) (ps : Pools) (hlen : ps.length ≤ fuel)
    (hpools : ∀ p ∈ ps, row (a p.1) ∈ p.2) :
    ps.map (fun p => (p.1, row (a p.1))) ∈ search fuel ps := by
  induction fuel generalizing ps with
  | zero =>
    cases ps with
    | nil => simp [search]
    | cons p ps => simp at hlen
  | succ fuel ih =>
    rcases ps with _ | ⟨⟨v, options⟩, rest⟩
    · simp [search]
    · have hv := hpools (v, options) (by simp)
      let remaining := restrict v (row (a v)) rest
      have hrest : ∀ p ∈ remaining, row (a p.1) ∈ p.2 := by
        intro p hp
        obtain ⟨⟨u, choices⟩, hu, rfl⟩ := List.mem_map.mp hp
        exact List.mem_filter.mpr ⟨hpools (u, choices) (by simp [hu]),
          by simp [compatible, hskew u v]⟩
      have hnonempty : remaining.any (fun p => p.2.isEmpty) = false := by
        rw [List.any_eq_false]
        intro p hp
        simp [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (hrest p hp))]
      have hlen' : remaining.length ≤ fuel := by
        simpa [remaining, restrict] using hlen
      have hmap : remaining.map (fun p => (p.1, row (a p.1))) =
          rest.map (fun p => (p.1, row (a p.1))) := by
        simp [remaining, restrict, List.map_map, Function.comp_def]
      simp only [search, List.map_cons, List.mem_flatMap]
      refine ⟨row (a v), hv, ?_⟩
      change _ ∈ if remaining.any _ then [] else (search fuel remaining).map _
      simp only [hnonempty, Bool.false_eq_true, ite_false]
      exact List.mem_map.mpr ⟨_, by rw [← hmap]; exact ih _ hlen' hrest, rfl⟩

/-- Try the more restrictive labels first. This order still covers every vertex. -/
private def order : List Vertex := [7, 3, 1, 5, 9, 2, 8, 0, 10, 6, 4]

private theorem mem_order (v : Vertex) : v ∈ order := by
  fin_cases v <;> decide

private def enumerate (high : Vertex) : List Assignment :=
  search 11 (order.map fun v => (v, domain high v))

/-- Every complete signed assignment satisfying the local constraints and skew symmetry occurs. -/
private theorem enumerate_complete (a : Vertex → Vertex → ℤ) (high : Vertex)
    (hsigns : ∀ v u, a v u = 0 ∨ a v u = 1 ∨ a v u = -1)
    (hdiag : ∀ v, a v v = 0) (hskew : ∀ v u, a v u = -a u v)
    (hdeg : ∀ v, Degree vertices (a v) = if v = high then 4 else 3)
    (hbal : ∀ v, Balance vertices (a v) = 0) :
    order.map (fun v => (v, row (a v))) ∈ enumerate high := by
  unfold enumerate
  rw [show order.map (fun v => (v, row (a v))) =
      (order.map fun v => (v, domain high v)).map (fun p => (p.1, row (a p.1)))
    by simp [List.map_map, Function.comp_def]]
  apply search_complete a hskew 11
  · simp [order]
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    have h := generate_complete v (a v) (hsigns v) (hdiag v) vertices
    rwa [hdeg v, hbal v] at h

/-- Expand from vertex 0. The certificate checks closure of the resulting set. -/
private def reached (g : Assignment) : Nat → List Vertex
  | 0 => [0]
  | n + 1 =>
    let seen := reached g n
    vertices.filter fun u =>
      seen.contains u || g.any (fun (v, r) => seen.contains v && entry r u != 0)

private def properClosed (g : Assignment) (seen : List Vertex) : Bool :=
  seen.contains 0 &&
    vertices.any (fun u => !seen.contains u) &&
    g.all (fun (v, r) => !seen.contains v ||
      vertices.all (fun u => entry r u == 0 || seen.contains u))

private def disconnected (g : Assignment) : Bool := properClosed g (reached g 2)

private theorem exists_proper_closed (g : Assignment) (h : disconnected g = true) :
    ∃ seen : List Vertex, (0 : Vertex) ∈ seen ∧ (∃ u : Vertex, u ∉ seen) ∧
      ∀ v r, (v, r) ∈ g → v ∈ seen → ∀ u, entry r u ≠ 0 → u ∈ seen := by
  let seen := reached g 2
  have hc := h
  change properClosed g seen = true at hc
  simp only [properClosed, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.not_eq_true', List.all_eq_true] at hc
  obtain ⟨⟨h₀, w, _, hw⟩, hclosed⟩ := hc
  refine ⟨seen, h₀, ⟨w, by simpa using hw⟩, ?_⟩
  intro v r hv hs u hu
  have hstep := hclosed (v, r) hv
  simp [hs] at hstep
  simpa [hu, List.contains_iff_mem] using hstep u (mem_vertices u)

namespace Masked

/-- One bit per row in the original domain order. -/
private def mask (keep : Row → Bool) : List Row → Nat
  | [] => 0
  | r :: rs => 2 * mask keep rs + (keep r).toNat

private def select (bits : Nat) : List Row → List Row
  | [] => []
  | r :: rs =>
    if bits == 0 then []
    else
      let rest := select (bits >>> 1) rs
      if bits.testBit 0 then r :: rest else rest

private structure Pool where
  vertex : Vertex
  rows : List Row
  allowed : Array (Nat × Nat × Nat)
  active : Nat
  deriving DecidableEq

private def signMasks (rs : List Row) : Array (Nat × Nat × Nat) :=
  (vertices.map fun u =>
    (mask (fun r => entry r u == 0) rs,
     mask (fun r => entry r u == -1) rs,
     mask (fun r => entry r u == 1) rs)).toArray

private def prepare (v : Vertex) (rs : List Row) : Pool :=
  ⟨v, rs, signMasks rs, mask (fun _ => true) rs⟩

private def allowedBy (p : Pool) (v : Vertex) (r : Row) : Nat :=
  let masks := p.allowed[v.val]?.getD (0, 0, 0)
  let s := entry r p.vertex
  if s == 0 then masks.1 else if s == 1 then masks.2.1 else if s == -1 then masks.2.2
  else mask (compatible v r p.vertex) p.rows

/-- Stop as soon as a remaining vertex has an empty domain. -/
private def restrict (v : Vertex) (r : Row) : List Pool → Option (List Pool)
  | [] => some []
  | p :: ps =>
    let active := p.active &&& allowedBy p v r
    if active == 0 then none
    else (restrict v r ps).map (fun rest => {p with active} :: rest)

private def search : Nat → List Pool → List Assignment
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, p :: ps =>
    (select p.active p.rows).flatMap fun r =>
      match restrict p.vertex r ps with
      | none => []
      | some rest => (search fuel rest).map ((p.vertex, r) :: ·)

private def enumerate (high : Vertex) : List Assignment :=
  search 11 (order.map fun v => prepare v (domain high v))

private theorem select_zero (rs : List Row) : select 0 rs = [] := by
  cases rs <;> rfl

private theorem select_cons (bits : Nat) (r : Row) (rs : List Row) :
    select bits (r :: rs) =
      if bits.testBit 0 then r :: select (bits >>> 1) rs else select (bits >>> 1) rs := by
  by_cases h : bits = 0
  · subst bits
    simp [select, select_zero]
  · simp [select, h]

private theorem mask_head (keep : Row → Bool) (r : Row) (rs : List Row) :
    (mask keep (r :: rs)).testBit 0 = keep r := by
  cases h : keep r <;> simp [mask, h, Nat.testBit_zero]

private theorem mask_tail (keep : Row → Bool) (r : Row) (rs : List Row) :
    mask keep (r :: rs) >>> 1 = mask keep rs := by
  cases h : keep r <;> simp [mask, h, Nat.shiftRight_eq_div_pow]; omega

private theorem mask_lt (keep : Row → Bool) (rs : List Row) :
    mask keep rs < 2 ^ rs.length := by
  induction rs with
  | nil => simp [mask]
  | cons r rs ih =>
    cases h : keep r <;> simp only [mask, h, Bool.toNat, Bool.cond_false, Bool.cond_true, List.length_cons, Nat.pow_succ] <;> omega

private theorem select_mask (keep : Row → Bool) (rs : List Row) :
    select (mask keep rs) rs = rs.filter keep := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [select_cons, mask_head, mask_tail, ih]
    cases h : keep r <;> simp [h]

private theorem select_inter (bits : Nat) (keep : Row → Bool) (rs : List Row) :
    select (bits &&& mask keep rs) rs = (select bits rs).filter keep := by
  induction rs generalizing bits with
  | nil => rfl
  | cons r rs ih =>
    rw [select_cons, select_cons, Nat.testBit_and, Nat.shiftRight_and_distrib,
      mask_head, mask_tail, ih]
    cases bits.testBit 0 <;> cases h : keep r <;> simp [h]

private theorem select_eq_nil {bits : Nat} {rs : List Row} (hbound : bits < 2 ^ rs.length) :
    select bits rs = [] ↔ bits = 0 := by
  induction rs generalizing bits with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hbound
    simp [show bits = 0 by omega, select]
  | cons r rs ih =>
    rw [select_cons]
    have htail : bits >>> 1 < 2 ^ rs.length := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using hbound
    cases h : bits.testBit 0 with
    | true =>
      have hne : bits ≠ 0 := by
        intro hz
        simp [hz] at h
      simp [hne]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [ih htail, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hmod := Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
      omega

private def Pool.Valid (p : Pool) : Prop :=
  p.active < 2 ^ p.rows.length ∧ p.allowed = signMasks p.rows

private def decode (p : Pool) : Vertex × List Row := (p.vertex, select p.active p.rows)

private theorem allowedBy_eq (p : Pool) (hp : p.Valid) (v : Vertex) (r : Row) :
    allowedBy p v r = mask (compatible v r p.vertex) p.rows := by
  have hv : v.val < vertices.length := by simp [vertices]
  have hget : vertices[v.val] = v := by simp [vertices]
  simp only [allowedBy, hp.2, signMasks, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hv, hget, Option.map_some, Option.getD_some]
  unfold compatible
  by_cases h0 : entry r p.vertex = 0
  · simp [h0]
  by_cases h1 : entry r p.vertex = 1
  · simp [h1]
  by_cases hn : entry r p.vertex = -1 <;> simp [h0, h1, hn]

private theorem restrict_valid (v : Vertex) (r : Row) {ps rest : List Pool}
    (hps : ∀ p ∈ ps, Pool.Valid p) (he : restrict v r ps = some rest) :
    ∀ p ∈ rest, Pool.Valid p := by
  induction ps generalizing rest with
  | nil =>
    simp [restrict] at he
    subst rest
    simp
  | cons p ps ih =>
    have hp := hps p (by simp)
    have htail : ∀ q ∈ ps, Pool.Valid q := fun q hq => hps q (by simp [hq])
    simp only [restrict] at he
    split at he
    · contradiction
    cases hrest : restrict v r ps with
    | none => simp [hrest] at he
    | some tail =>
      simp only [hrest, Option.map_some, Option.some.injEq] at he
      subst rest
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨Nat.lt_of_le_of_lt Nat.and_le_left hp.1, hp.2⟩
      · exact ih htail hrest q hq

private def restrictList (v : Vertex) (r : Row) (ps : Pools) : Option Pools :=
  let filtered := Rows.restrict v r ps
  if filtered.any (fun p => p.2.isEmpty) then none else some filtered

private theorem restrict_eq (v : Vertex) (r : Row) (ps : List Pool)
    (hps : ∀ p ∈ ps, Pool.Valid p) :
    (restrict v r ps).map (List.map decode) = restrictList v r (ps.map decode) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hps p (by simp)
    have htail : ∀ q ∈ ps, Pool.Valid q := fun q hq => hps q (by simp [hq])
    let updated : Pool := {p with active := p.active &&& allowedBy p v r}
    have hdecoded : decode updated = (p.vertex,
        (decode p).2.filter (compatible v r p.vertex)) := by
      simp only [decode, updated, allowedBy_eq p hp v r, select_inter]
    have hnil : (decode updated).2.isEmpty = (updated.active == 0) := by
      have hbound : updated.active < 2 ^ updated.rows.length :=
        Nat.lt_of_le_of_lt Nat.and_le_left hp.1
      cases hs : (decode updated).2 with
      | nil =>
        have hz : updated.active = 0 := (select_eq_nil hbound).mp hs
        simp [hz]
      | cons a as =>
        have hz : updated.active ≠ 0 := by
          intro hz
          simp [decode, hz, select_zero] at hs
        simp [hz]
    have hraw : Rows.restrict v r ((p :: ps).map decode) =
        decode updated :: Rows.restrict v r (ps.map decode) := by
      change (p.vertex, (decode p).2.filter (compatible v r p.vertex)) ::
        Rows.restrict v r (ps.map decode) = _
      rw [hdecoded]
    change (if updated.active == 0 then none
      else (restrict v r ps).map (fun tail => updated :: tail)).map (List.map decode) = _
    unfold restrictList
    rw [hraw]
    simp only [List.any_cons, hnil]
    by_cases he : updated.active == 0
    · simp [he]
    · simp only [he, Bool.false_or, Bool.false_eq_true, ite_false]
      have ht := ih htail
      unfold restrictList at ht
      by_cases hall : (Rows.restrict v r (ps.map decode)).any (fun p => p.2.isEmpty)
      · simp only [hall, ite_true] at ht ⊢
        cases hr : restrict v r ps with
        | none => rfl
        | some tail => simp [hr] at ht
      · simp only [hall, Bool.false_eq_true, ite_false] at ht ⊢
        cases hr : restrict v r ps with
        | none => simp [hr] at ht
        | some tail =>
          simp only [hr, Option.map_some, Option.some.injEq] at ht
          exact congrArg (fun xs => some (decode updated :: xs)) ht

private theorem search_eq (fuel : Nat) (ps : List Pool) (hps : ∀ p ∈ ps, Pool.Valid p) :
    search fuel ps = Rows.search fuel (ps.map decode) := by
  induction fuel generalizing ps with
  | zero => cases ps <;> rfl
  | succ fuel ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have htail : ∀ q ∈ ps, Pool.Valid q := fun q hq => hps q (by simp [hq])
      unfold search
      simp only [List.map_cons, Rows.search]
      apply congrArg ((select p.active p.rows).flatMap)
      funext r
      change (match restrict p.vertex r ps with
        | none => []
        | some rest => (search fuel rest).map ((p.vertex, r) :: ·)) =
        (if (Rows.restrict p.vertex r (ps.map decode)).any (fun p => p.2.isEmpty)
         then [] else
           (Rows.search fuel (Rows.restrict p.vertex r (ps.map decode))).map
             ((p.vertex, r) :: ·))
      have he := restrict_eq p.vertex r ps htail
      unfold restrictList at he
      cases hr : restrict p.vertex r ps with
      | none =>
        rw [hr] at he
        simp only [Option.map_none] at he
        split at he
        · rename_i hall
          simp only [hall, ite_true]
        · contradiction
      | some rest =>
        rw [hr] at he
        simp only [Option.map_some] at he
        split at he
        · contradiction
        · rename_i hn
          simp only [Option.some.injEq] at he
          simp only [hn, Bool.false_eq_true, ite_false]
          rw [ih rest (restrict_valid p.vertex r htail hr), he]

/-- The bitmap search returns exactly the original list, in the original order. -/
private theorem enumerate_eq (high : Vertex) : enumerate high = Rows.enumerate high := by
  unfold enumerate Rows.enumerate
  rw [search_eq]
  · simp [List.map_map, Function.comp_def, decode, prepare, select_mask]
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨mask_lt _ _, rfl⟩

end Masked
end Rows

section
private def arcs : Finset (Fin 11 × Fin 11) :=
  {(0, 1), (0, 2), (1, 9), (1, 10), (2, 9), (3, 1),
   (3, 5), (4, 0), (4, 8), (5, 10), (6, 1), (6, 5),
   (7, 3), (7, 6), (8, 1), (8, 2), (9, 4), (10, 7)}

private def witness : Digraph (Fin 11) := ⟨fun u v => (u,v) ∈ arcs⟩

private def labels (v : Fin 11) : ℤ := (v.val : ℤ) + 1

private instance witness_adj_decidable : DecidableRel witness.Adj :=
  inferInstanceAs (DecidableRel (fun u v : Fin 11 => (u,v) ∈ arcs))

private instance underlying_adj_decidable : DecidableRel witness.toSimpleGraphInclusive.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel witness.Adj).Adj)

private theorem witness_oriented : Std.Asymm witness.Adj := by
  apply asymm_def.mpr
  decide +kernel

private theorem labels_consecutive : IsConsecutiveLabeling labels := by
  let shift : ℕ ↪ ℤ := Nat.castEmbedding.trans (addLeftEmbedding 1)
  let shiftedFin : Fin 11 ↪ ℤ := Fin.valEmbedding.trans shift
  have image_eq : shiftedFin '' Set.univ = Set.Icc (1 : ℤ) (↑(11 : ℕ)) := by
    rw [← Finset.coe_univ, ← Finset.coe_map, ← Finset.coe_Icc,
      show shiftedFin = Fin.valEmbedding.trans shift from rfl, ← Finset.map_map,
      Fin.map_valEmbedding_univ, Nat.Iio_eq_range, Int.Icc_eq_finset_map,
      add_sub_cancel_right, Int.toNat_natCast]
  have labels_eq : (shiftedFin : Fin 11 → ℤ) = labels := by
    funext v
    change (1 : ℤ) + (v.val : ℤ) = (v.val : ℤ) + 1
    exact add_comm _ _
  have bijective := shiftedFin.injective.bijOn_image (s := Set.univ)
  rw [image_eq, labels_eq] at bijective
  simpa only [IsConsecutiveLabeling, Fintype.card_fin] using bijective

private def computableWeight (x : Fin 11) : ℤ :=
  (∑ y : Fin 11, if (y, x) ∈ arcs then labels y else 0) -
    (∑ y : Fin 11, if (x, y) ∈ arcs then labels y else 0)

private theorem witness_weights : ∀ x : Fin 11, weight witness labels x = 0 := by
  have hcomputed : ∀ x : Fin 11, computableWeight x = 0 := by decide +kernel
  intro x
  suffices weight witness labels x = computableWeight x from this.trans (hcomputed x)
  classical
  simp only [weight, computableWeight, Set.mem_ofPred_eq, witness]
  congr 1
  · apply Finset.sum_congr rfl
    intro y _
    by_cases h : (y, x) ∈ arcs <;> simp [h]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases h : (x, y) ∈ arcs <;> simp [h]

private theorem witness_ddm : IsDDMLabeling witness labels := by
  exact ⟨labels_consecutive, 0, witness_weights⟩

private theorem witness_edges : edgeCount witness = 18 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  decide +kernel

private theorem witness_connected : witness.toSimpleGraphInclusive.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  have h0 : witness.toSimpleGraphInclusive.Reachable 0 0 := SimpleGraph.Reachable.refl _
  have h1 : witness.toSimpleGraphInclusive.Reachable 0 1 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 1 from by decide +kernel).reachable
  have h2 : witness.toSimpleGraphInclusive.Reachable 0 2 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 2 from by decide +kernel).reachable
  have h4 : witness.toSimpleGraphInclusive.Reachable 0 4 :=
    h0.trans (show witness.toSimpleGraphInclusive.Adj 0 4 from by decide +kernel).reachable
  have h3 : witness.toSimpleGraphInclusive.Reachable 0 3 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 3 from by decide +kernel).reachable
  have h6 : witness.toSimpleGraphInclusive.Reachable 0 6 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 6 from by decide +kernel).reachable
  have h8 : witness.toSimpleGraphInclusive.Reachable 0 8 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 8 from by decide +kernel).reachable
  have h9 : witness.toSimpleGraphInclusive.Reachable 0 9 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 9 from by decide +kernel).reachable
  have h10 : witness.toSimpleGraphInclusive.Reachable 0 10 :=
    h1.trans (show witness.toSimpleGraphInclusive.Adj 1 10 from by decide +kernel).reachable
  have h5 : witness.toSimpleGraphInclusive.Reachable 0 5 :=
    h3.trans (show witness.toSimpleGraphInclusive.Adj 3 5 from by decide +kernel).reachable
  have h7 : witness.toSimpleGraphInclusive.Reachable 0 7 :=
    h3.trans (show witness.toSimpleGraphInclusive.Adj 3 7 from by decide +kernel).reachable
  intro v
  fin_cases v <;> assumption

end

section
open Rows
variable {V : Type} [Fintype V]

private theorem exists_labelEquiv {f : V → ℤ} (hcard : Fintype.card V = 11)
    (hf : IsConsecutiveLabeling f) :
    ∃ e : V ≃ Vertex, ∀ v, val (e v) = f v := by
  have hf' : Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 11) := by
    simpa [IsConsecutiveLabeling, hcard] using hf
  have hl : Set.BijOn labels Set.univ (Set.Icc (1 : ℤ) 11) := by
    simpa [IsConsecutiveLabeling] using labels_consecutive
  let ef := hf'.equiv f
  let el := hl.equiv labels
  let e : V ≃ Vertex :=
    (Equiv.Set.univ V).symm.trans (ef.trans (el.symm.trans (Equiv.Set.univ Vertex)))
  refine ⟨e, fun v => ?_⟩
  exact congrArg Subtype.val (el.apply_symm_apply (ef ⟨v, Set.mem_univ _⟩))

open Classical in
private theorem exists_degree_four {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 11) (hasymm : Std.Asymm D.Adj)
    (hdegree : ∀ v, 0 < D.toSimpleGraphInclusive.degree v)
    (hlabel : IsDDMLabeling D f) (hcount : edgeCount D = 17) :
    ∃ w : V, ∀ v, D.toSimpleGraphInclusive.degree v = if v = w then 4 else 3 := by
  let d := D.toSimpleGraphInclusive.degree
  have hpos (v : V) : 0 < f v := by
    have hv := (hlabel.1.mapsTo (Set.mem_univ v)).1
    omega
  have hinj : Function.Injective f :=
    fun _ _ h => hlabel.1.injOn (Set.mem_univ _) (Set.mem_univ _) h
  have hmin (v : V) : 3 ≤ d v :=
    three_le_degree hasymm hpos hinj v (hdegree v) (weight_eq_zero hlabel v)
  have hsum : ∑ v, d v = 34 := by
    change ∑ v, D.toSimpleGraphInclusive.degree v = 34
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← edgeCount_eq_card_edgeFinset D hasymm,
      hcount]
  let excess := fun v => d v - 3
  have hsplit : ∑ v, d v = ∑ v, (3 + excess v) :=
    Finset.sum_congr rfl (fun v _ => (Nat.add_sub_of_le (hmin v)).symm)
  have hexcess : ∑ v, excess v = 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard] at hsplit
    simp only [nsmul_eq_mul] at hsplit
    omega
  obtain ⟨w, hw⟩ : ∃ w, 0 < excess w := by
    by_contra! h
    have hzero : ∑ v, excess v = 0 :=
      Finset.sum_eq_zero (fun v _ => Nat.eq_zero_of_le_zero (h v))
    omega
  have htotal := Finset.sum_erase_add Finset.univ excess (Finset.mem_univ w)
  rw [hexcess] at htotal
  refine ⟨w, fun v => ?_⟩
  by_cases hv : v = w
  · subst v
    rw [ite_eq_left rfl]
    change 0 < d w - 3 at hw
    change (∑ x ∈ Finset.univ.erase w, excess x) + (d w - 3) = 1 at htotal
    change d w = 4
    omega
  · rw [ite_eq_right hv]
    have hle := Finset.single_le_sum (f := excess) (fun x _ => Nat.zero_le (excess x))
      (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
    change d v - 3 ≤ _ at hle
    change d v = 3
    have hlow := hmin v
    omega

open Classical in
private noncomputable def signed (D : Digraph V) (v u : V) : ℤ :=
  (if D.Adj u v then 1 else 0) - (if D.Adj v u then 1 else 0)

omit [Fintype V] in
open Classical in
private theorem signed_ne_zero_iff {D : Digraph V} (hasymm : Std.Asymm D.Adj) (v u : V) :
    signed D v u ≠ 0 ↔ D.toSimpleGraphInclusive.Adj v u := by
  by_cases h : D.Adj v u
  · have hn := (asymm_def.mp hasymm h)
    simp [signed, underlying_adj_iff hasymm, h, hn]
  · by_cases hn : D.Adj u v <;> simp [signed, underlying_adj_iff hasymm, h, hn]

open Classical in
/-- A seventeen-arc orientation with no isolated vertices yields an enumerated assignment
whose entries recover the underlying adjacency relation. -/
private theorem seventeen_arcs_yields_signed_rows {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 11) (hasymm : Std.Asymm D.Adj)
    (hdegree : ∀ v, 0 < D.toSimpleGraphInclusive.degree v)
    (hlabel : IsDDMLabeling D f) (hcount : edgeCount D = 17) :
    ∃ (e : V ≃ Vertex) (high : Vertex) (g : Assignment), g ∈ enumerate high ∧
      ∀ v : V, ∃ r : Row, (e v, r) ∈ g ∧
        ∀ u : V, entry r (e u) ≠ 0 ↔ D.toSimpleGraphInclusive.Adj v u := by
  obtain ⟨e, he⟩ := exists_labelEquiv hcard hlabel.1
  obtain ⟨w, hw⟩ := exists_degree_four hcard hasymm hdegree hlabel hcount
  let a : Vertex → Vertex → ℤ := fun v u => signed D (e.symm v) (e.symm u)
  have hsign : ∀ v u, a v u = 0 ∨ a v u = 1 ∨ a v u = -1 := by
    intro v u
    unfold a signed
    split <;> split <;> decide
  have hdiag : ∀ v, a v v = 0 := fun v => sub_self _
  have hskew : ∀ v u, a v u = -a u v := by
    intro v u
    unfold a signed
    omega
  have hdegree' (v : Vertex) :
      Degree vertices (a v) = if v = e w then 4 else 3 := by
    have hcongr : (D.toSimpleGraphInclusive.neighborFinset (e.symm v)).card =
        (Finset.univ.filter (fun u => a v u ≠ 0)).card := by
      apply Finset.card_equiv e
      intro x
      simpa [a, SimpleGraph.mem_neighborFinset] using
        (signed_ne_zero_iff hasymm (e.symm v) x).symm
    have hp : (fun u => a v u != 0) = (fun u => decide (a v u ≠ 0)) := by
      funext u
      by_cases hz : a v u = 0 <;> simp [hz]
    have hsize : Degree vertices (a v) =
        (Finset.univ.filter (fun u => a v u ≠ 0)).card := by
      rw [Degree, hp, vertices, ← List.Nodup.card_eq_countP (List.nodup_finRange 11)]
      simp
    rw [hsize, ← hcongr, ← SimpleGraph.degree, hw]
    simp [Equiv.symm_apply_eq]
  have hbalance (v : Vertex) : Balance vertices (a v) = 0 := by
    rw [Balance, vertices, ← List.sum_toFinset _ (List.nodup_finRange 11),
      List.toFinset_finRange, ← e.sum_comp (fun u => val u * a v u)]
    simp only [he, a, Equiv.symm_apply_apply]
    have hz := weight_eq_zero hlabel (e.symm v)
    simpa only [weight, Set.mem_ofPred_eq, signed, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero] using hz
  refine ⟨e, e w, order.map (fun v => (v, row (a v))),
    enumerate_complete a (e w) hsign hdiag hskew hdegree' hbalance, ?_⟩
  intro v
  refine ⟨row (a (e v)), List.mem_map.mpr ⟨e v, mem_order (e v), rfl⟩, ?_⟩
  intro u
  simpa [a] using signed_ne_zero_iff hasymm v u

open Classical in
/-- A certificate excluding connected signed assignments excludes every 17-arc graph. -/
private theorem eighteen_le_edgeCount_of_certificate
    (certificate : ∀ high, (enumerate high).all disconnected = true) {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 11) (hasymm : Std.Asymm D.Adj)
    (hconn : D.toSimpleGraphInclusive.Connected) (hlabel : IsDDMLabeling D f) :
    18 ≤ edgeCount D := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdegree (v : V) := hconn.preconnected.degree_pos_of_nontrivial v
  have hlower := (three_mul_card_le_two_mul_edgeCount D f hasymm hlabel hdegree).1
  by_contra! hsmall
  have hcount : edgeCount D = 17 := by omega
  obtain ⟨e, high, g, hg, hrows⟩ :=
    seventeen_arcs_yields_signed_rows hcard hasymm hdegree hlabel hcount
  have hdisc := List.all_eq_true.mp (certificate high) g hg
  obtain ⟨seen, hzero, ⟨z, hz⟩, hclosed⟩ := exists_proper_closed g hdisc
  let S : Set V := {v | e v ∈ seen}
  have hstep (u v : V) (huv : D.toSimpleGraphInclusive.Adj u v) (hu : u ∈ S) : v ∈ S := by
    obtain ⟨r, hr, hadj⟩ := hrows u
    exact hclosed (e u) r hr hu (e v) ((hadj v).mpr huv)
  let H := (⊤ : D.toSimpleGraphInclusive.Subgraph).induce S
  have hclosedAdj (u : V) (hu : u ∈ H.verts) (v : V)
      (huv : D.toSimpleGraphInclusive.Adj u v) : H.Adj u v :=
    ⟨hu, hstep u v huv hu, SimpleGraph.Subgraph.top_adj.mpr huv⟩
  have hstart : e.symm 0 ∈ S := by simpa [S] using hzero
  have hend : e.symm z ∈ S := (hconn (e.symm 0) (e.symm z)).mem_subgraphVerts hclosedAdj hstart
  exact hz (by simpa [S] using hend)

end

namespace Rows
section
private def rows3_0_0 : List Row := [
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0]
]
private def rows3_0_1 : List Row := [
  [0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0]
]
private def pool3_0 : Masked.Pool := ⟨0, rows3_0_0 ++ rows3_0_1,
  ([(4294967295, 0, 0), (262143, 4261412864, 33292288), (2130444543, 2147737600, 16785152), (3212701443, 1073873120, 8392732), (1589573484, 553713794, 2151680017), (2942270388, 276856898, 1075840009), (3618483675, 138432544, 538051076), (3956725503, 69216256, 269025536), (4125850479, 34604048, 134512768), (4227317175, 524808, 67125312), (4261142232, 262405, 33562658)]).toArray, 4294967295⟩
private theorem pool3_0_eq :
    pool3_0 = Masked.prepare 0 (generate 0 vertices 3 0) := by
  decide +kernel

private def rows3_1_0 : List Row := [
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0]
]
private def rows3_1_1 : List Row := [
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_1 : Masked.Pool := ⟨1, rows3_1_0 ++ rows3_1_1,
  ([(262143, 17112760320, 66846720), (17179869183, 0, 0), (8556118271, 8590188544, 33562368), (4244500227, 4328653024, 8606715932), (10712184684, 2164326530, 4303357969), (13946026932, 1082163266, 2151678985), (15562812891, 541085728, 1075970564), (16371341055, 270542848, 537985280), (16775609199, 135267344, 268992640), (16977739191, 67633672, 134496320), (17112489688, 262405, 67117090)]).toArray, 17179869183⟩
private theorem pool3_1_eq :
    pool3_1 = Masked.prepare 1 (generate 1 vertices 3 0) := by
  decide +kernel

private def rows3_2_0 : List Row := [
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0]
]
private def rows3_2_1 : List Row := [
  [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0]
]
private def pool3_2 : Masked.Pool := ⟨2, rows3_2_0 ++ rows3_2_1,
  ([(1048575, 17045651456, 133169152), (17178820863, 1032192, 16128), (17179869183, 0, 0), (8522292995, 8590459104, 67117084), (4194037612, 4362338434, 8623493137), (10686420916, 2181177410, 4312270857), (13933145051, 1090588704, 2156135428), (15556507135, 545294336, 1078067712), (16368188015, 272647184, 539033984), (16774036919, 136315400, 269516864), (17044586200, 1048837, 134234146)]).toArray, 17179869183⟩
private theorem pool3_2_eq :
    pool3_2 = Masked.prepare 2 (generate 2 vertices 3 0) := by
  decide +kernel

private def rows3_3_0 : List Row := [
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]
]
private def rows3_3_1 : List Row := [
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_3 : Masked.Pool := ⟨3, rows3_3_0 ++ rows3_3_1,
  ([(4194303, 68182605824, 532676608), (34087109631, 34363867136, 268499968), (34089171971, 270533568, 34359771196), (68719476735, 0, 0), (51402194396, 17180951042, 136331297), (42747813612, 8724676866, 17246986257), (55732580215, 4362354816, 8624541704), (62226027931, 2181177440, 4312271364), (65472752367, 1090588688, 2156135680), (67096147831, 545261576, 1078067328), (68178344888, 4195333, 536936514)]).toArray, 68719476735⟩
private theorem pool3_3_eq :
    pool3_3 = Masked.prepare 3 (generate 3 vertices 3 0) := by
  decide +kernel

private def rows3_4_0 : List Row := [
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0],
  [0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]
]
private def rows3_4_1 : List Row := [
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_4 : Masked.Pool := ⟨4, rows3_4_0 ++ rows3_4_1,
  ([(4194303, 68182605824, 532676608), (34087112703, 34363801600, 268562432), (16777211919, 17448308480, 34493956336), (51403224944, 136316940, 17179934851), (68719476735, 0, 0), (60059188149, 8591049736, 69238850), (55733368154, 4362601092, 8623507489), (62225342191, 2181333248, 4312801296), (65472408511, 1090666560, 2156401664), (67096010197, 545267746, 1078198792), (68178276074, 4198417, 537002244)]).toArray, 68719476735⟩
private theorem pool3_4_eq :
    pool3_4 = Masked.prepare 4 (generate 4 vertices 3 0) := by
  decide +kernel

private def rows3_5_0 : List Row := [
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]
]
private def rows3_5_1 : List Row := [
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_5 : Masked.Pool := ⟨5, rows3_5_0 ++ rows3_5_1,
  ([(4194303, 68182605824, 532676608), (34087112703, 34363801600, 268562432), (16775049231, 17450405632, 34494021872), (42748344176, 8724154380, 17246978179), (60059188149, 68224008, 8592064578), (68719476735, 0, 0), (64389330266, 4295524996, 34621473), (62226422447, 2181300544, 4311753744), (65472409589, 1090666498, 2156400648), (67096010207, 545267744, 1078198784), (68178276074, 4198417, 537002244)]).toArray, 68719476735⟩
private theorem pool3_5_eq :
    pool3_5 = Masked.prepare 5 (generate 5 vertices 3 0) := by
  decide +kernel

private def rows3_6_0 : List Row := [
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1],
  [0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0],
  [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]
]
private def rows3_6_1 : List Row := [
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_6 : Masked.Pool := ⟨6, rows3_6_0 ++ rows3_6_1,
  ([(4194303, 68182605824, 532676608), (34087112703, 34363801600, 268562432), (16775049279, 17450405376, 34494022080), (42747264963, 8725200944, 17247010828), (55731746516, 4362143778, 8625586441), (64389331816, 34112530, 4296032389), (68719476735, 0, 0), (66554401983, 2147762944, 17311808), (65472949079, 1090650248, 2155877408), (67096010731, 545267716, 1078198288), (68178275772, 4198465, 537002498)]).toArray, 68719476735⟩
private theorem pool3_6_eq :
    pool3_6 = Masked.prepare 6 (generate 6 vertices 3 0) := by
  decide +kernel

private def rows3_7_0 : List Row := [
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0],
  [0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0]
]
private def rows3_7_1 : List Row := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_7 : Masked.Pool := ⟨7, rows3_7_0 ++ rows3_7_1,
  ([(16777215, 272730423296, 2130706432), (136348450815, 137455206400, 1074249728), (67100197119, 69801621504, 137976088320), (170989050627, 34900812000, 68988044316), (222924832620, 17450664066, 34502410257), (248902446516, 8724287554, 17251172873), (266217607899, 68226080, 8592072964), (274877906943, 0, 0), (270547758447, 4295524880, 34623616), (268385121975, 2181038344, 4311746624), (272713105368, 16793605, 2148007970)]).toArray, 274877906943⟩
private theorem pool3_7_eq :
    pool3_7 = Masked.prepare 7 (generate 7 vertices 3 0) := by
  decide +kernel

private def rows3_8_0 : List Row := [
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0],
  [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0]
]
private def rows3_8_1 : List Row := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [-1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_8 : Masked.Pool := ⟨8, rows3_8_0 ++ rows3_8_1,
  ([(16777215, 272730423296, 2130706432), (136348450815, 137455206400, 1074249728), (67100196927, 69801622528, 137976087488), (170989051331, 34900811824, 68988043788), (222924828412, 17450668034, 34502410497), (248901369812, 8725332002, 17251205129), (261890168171, 4362144272, 8625594500), (270547757759, 34112768, 4296036416), (274877906943, 0, 0), (272713103191, 2147500168, 17303584), (272713644968, 16777285, 2147484690)]).toArray, 274877906943⟩
private theorem pool3_8_eq :
    pool3_8 = Masked.prepare 8 (generate 8 vertices 3 0) := by
  decide +kernel

private def rows3_9_0 : List Row := [
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1],
  [0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 1],
  [0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, -1],
  [0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 1],
  [0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, -1],
  [0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0]
]
private def rows3_9_1 : List Row := [
  [0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_9 : Masked.Pool := ⟨9, rows3_9_0 ++ rows3_9_1,
  ([(67108863, 1090921693184, 8522825728), (545393754111, 549821874176, 4295999488), (268401360959, 279206444032, 551903822784), (683956493763, 139603222576, 275951911436), (891699982036, 69802135586, 138009510153), (995605804924, 34901067778, 69004755073), (1047558708715, 17450533392, 34502385668), (1073536232127, 8724219136, 17251176512), (1090851387223, 68190344, 8592050208), (1099511627775, 0, 0), (1099510561704, 16453, 1049618)]).toArray, 1099511627775⟩
private theorem pool3_9_eq :
    pool3_9 = Masked.prepare 9 (generate 9 vertices 3 0) := by
  decide +kernel

private def rows3_10_0 : List Row := [
  [0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, 1, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 1, 0, 0, 1, 0, 0, -1, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0],
  [0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  [0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0],
  [0, 1, 0, 0, 0, 0, 1, 0, -1, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0],
  [0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0]
]
private def rows3_10_1 : List Row := [
  [1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [-1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [-1, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def pool3_10 : Masked.Pool := ⟨10, rows3_10_0 ++ rows3_10_1,
  ([(16777215, 1095216660480, 4278190080), (547591557119, 549772328960, 2147741696), (271648157711, 277033783040, 550829687024), (685579892592, 138516891660, 275414843523), (892537240501, 69258576904, 137715810370), (996024434138, 34629288452, 68857905185), (1047768028783, 17314644352, 34428954640), (1073639828415, 8657322048, 17214477312), (1086575861205, 4328529954, 8607236616), (1095199616746, 16781329, 4295229700), (1099511627775, 0, 0)]).toArray, 1099511627775⟩
private theorem pool3_10_eq :
    pool3_10 = Masked.prepare 10 (generate 10 vertices 3 0) := by
  decide +kernel


private def pools3 : Vertex → Masked.Pool
  | 0 => pool3_0
  | 1 => pool3_1
  | 2 => pool3_2
  | 3 => pool3_3
  | 4 => pool3_4
  | 5 => pool3_5
  | 6 => pool3_6
  | 7 => pool3_7
  | 8 => pool3_8
  | 9 => pool3_9
  | 10 => pool3_10

private theorem pools3_eq (v : Vertex) :
    pools3 v = Masked.prepare v (generate v vertices 3 0) := by
  fin_cases v
  · exact pool3_0_eq
  · exact pool3_1_eq
  · exact pool3_2_eq
  · exact pool3_3_eq
  · exact pool3_4_eq
  · exact pool3_5_eq
  · exact pool3_6_eq
  · exact pool3_7_eq
  · exact pool3_8_eq
  · exact pool3_9_eq
  · exact pool3_10_eq

private def rows4_0_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1],
  [0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1],
  [0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0],
  [0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0],
  [0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0],
  [0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1],
  [0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1],
  [0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0]
]
private def rows4_0_1 : List Row := [
  [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0],
  [0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0],
  [0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1],
  [0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1],
  [0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0]
]
private def rows4_0_2 : List Row := [
  [0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0],
  [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 1, 0, 0, -1],
  [0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0],
  [0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1],
  [0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, -1, 0, 0, 1, 0],
  [0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0]
]
private def rows4_0_3 : List Row := [
  [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, -1],
  [0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1],
  [0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0],
  [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0],
  [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0],
  [0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1],
  [0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0],
  [0, 1, -1, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0],
  [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0],
  [0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1],
  [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0]
]
private def rows4_0_4 : List Row := [
  [0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 1],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0],
  [0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0],
  [0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0],
  [0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1],
  [0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0],
  [0, -1, -1, -1, 0, 0, 0, 0, 1, 0, 0]
]
private def pool4_0 : Masked.Pool := ⟨0, rows4_0_0 ++ rows4_0_1 ++ rows4_0_2 ++ rows4_0_3 ++ rows4_0_4,
  ([(324518553658426726783156020576255, 0, 0), (295147905179352825855, 324518244173416905438087295795200, 309484714673439889371955200), (316603466983543021375577915391, 283954041518576643898657208270848, 40247908672866539863123234390016), (141664750086431351261957818679295, 162417888189533595626469421219840, 20435915382461779894728780677120), (212723050682319872674742080126975, 101570581869787171339891645612032, 10224921106319682768522294837248), (268699411364490838449406025449535, 50706062773117191183263035505664, 5113079520818697150486959621056), (316812009209943668031035447641155, 5149849945568763475459807167408, 2556694502914295276660765767692), (320665436176835375626243357759872, 2574924972639113628149507981902, 1278192508952237528763154834481), (160330550482357119484090871548052, 1289939575028799275553125458249, 162898063601040808023512023569954), (242427027955192860377077314774592, 644969782792177234910556262565, 81446555920441689171168149539098), (283472482525710583867828276736808, 322793172202456267848342834194, 40723277960513686647479401005253)]).toArray, 324518553658426726783156020576255⟩
private theorem pool4_0_eq :
    pool4_0 = Masked.prepare 0 (generate 0 vertices 4 0) := by
  decide +kernel

private def rows4_1_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1],
  [0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1],
  [0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0],
  [0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0],
  [0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0],
  [0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1],
  [0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1],
  [0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0]
]
private def rows4_1_1 : List Row := [
  [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0],
  [0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0],
  [0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1],
  [0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1],
  [0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0]
]
private def rows4_1_2 : List Row := [
  [0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0],
  [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 1, 0, 0, -1],
  [0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0],
  [0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1],
  [0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0],
  [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1],
  [1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0]
]
private def rows4_1_3 : List Row := [
  [1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1],
  [1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0],
  [1, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0],
  [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
  [1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0],
  [1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1],
  [1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0],
  [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0],
  [1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1],
  [-1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0],
  [-1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1],
  [-1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [-1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0]
]
private def rows4_1_4 : List Row := [
  [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0],
  [-1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0],
  [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0],
  [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0],
  [-1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0],
  [-1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0]
]
private def pool4_1 : Masked.Pool := ⟨1, rows4_1_0 ++ rows4_1_1 ++ rows4_1_2 ++ rows4_1_3 ++ rows4_1_4,
  ([(295147905179352825855, 20282332232399215087680070090752, 77370957307431087828369408), (20282409603651670423947251286015, 0, 0), (19729744638826586458361430015, 19014835166045152591673869467648, 1247844692967691245815020388352), (9487842581335959022803347308543, 10156098838759055635702641328128, 638468183556655765441262649344), (14882263352309413588745679028223, 5080525302704727145109554987008, 319620948637529690092017270784), (16948433806318427658666019700799, 3174087951761626266444856507392, 159887845571616498836375077824), (18617897585653879565739895489603, 1584568095802242390264950342576, 79943922195548467942405453836), (9940336294171069130500765604224, 160935232183218952668113568334, 10181138077297382340778372113457), (15111527693777499728528104065172, 80467613730426226377985515849, 5090414296143744469041161704994), (17696814507721105159258799629888, 40387947268541299847229149349, 2545207148662023964841222506778), (18989612055688694197803182633768, 20193973634270087007483989010, 1272603574328706139136584663237)]).toArray, 20282409603651670423947251286015⟩
private theorem pool4_1_eq :
    pool4_1 = Masked.prepare 1 (generate 1 vertices 4 0) := by
  decide +kernel

private def rows4_2_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1],
  [0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1],
  [0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0],
  [0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0],
  [0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0],
  [0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1],
  [0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1],
  [0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0]
]
private def rows4_2_1 : List Row := [
  [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0],
  [0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0],
  [0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, -1, 0, 0, 1, 0],
  [0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0]
]
private def rows4_2_2 : List Row := [
  [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, -1],
  [0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1],
  [0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0],
  [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0],
  [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0],
  [0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1],
  [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0],
  [0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0],
  [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1],
  [1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0],
  [1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1],
  [1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0],
  [1, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0],
  [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0]
]
private def rows4_2_3 : List Row := [
  [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1],
  [1, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0],
  [1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [1, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1],
  [-1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0],
  [-1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1],
  [-1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [-1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [-1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0]
]
private def rows4_2_4 : List Row := [
  [-1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1],
  [-1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0],
  [-1, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
  [-1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
  [-1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0]
]
private def pool4_2 : Masked.Pool := ⟨2, rows4_2_0 ++ rows4_2_1 ++ rows4_2_2 ++ rows4_2_3 ++ rows4_2_4,
  ([(18446744073709551615, 20282390260838556589880455987200, 19342794667089993085747200), (4932422047947443420922904575, 19648603495253370835112248213504, 628873686350352145414080167936), (20282409603651670423947251286015, 0, 0), (9819408011232915263031296917503, 10144928297786707688565250195456, 318073294632047472350704173056), (14733270801648650363083620892671, 5389995769177580274643503153152, 159143032825439786220127240192), (17507830531238955866462287347775, 2694997884593401858525995416576, 79581187819312698958968521664), (8754534160113520667506527110211, 1346880047839533668650619290544, 10180995395698616087790104885260), (14517862580917558919202969180544, 674058993930186143629878526542, 5090488028803925361114403578929), (17717087430476530659914305603732, 20116846760605866721821221193, 2545205326414533897311124461090), (18997233951174979069207771899456, 10097109154104272609135890597, 1275078543322587082130343495962), (19642297733040517547780096308008, 5048479019206706297553554450, 635063391591946169869601423557)]).toArray, 20282409603651670423947251286015⟩
private theorem pool4_2_eq :
    pool4_2 = Masked.prepare 2 (generate 2 vertices 4 0) := by
  decide +kernel

private def rows4_3_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1],
  [0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1],
  [0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0],
  [0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0],
  [0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0],
  [0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1],
  [0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1],
  [0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0]
]
private def rows4_3_1 : List Row := [
  [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0],
  [0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1],
  [0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1],
  [0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0],
  [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 1, 0, 0, -1],
  [0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0],
  [0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, -1, 0, 0, 1, 0],
  [0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0],
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1],
  [0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0],
  [0, 1, -1, 0, 0, 0, -1, 1, 0, 0, 0]
]
private def rows4_3_2 : List Row := [
  [0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0],
  [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0],
  [0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0],
  [0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1],
  [0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0],
  [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
  [1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0],
  [1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1],
  [1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0],
  [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0]
]
private def rows4_3_3 : List Row := [
  [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1],
  [1, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0],
  [1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [1, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [-1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0],
  [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0],
  [-1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0],
  [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0],
  [-1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [-1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [-1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0]
]
private def rows4_3_4 : List Row := [
  [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1],
  [-1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0],
  [-1, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
  [-1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
  [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0]
]
private def pool4_3 : Masked.Pool := ⟨3, rows4_3_0 ++ rows4_3_1 ++ rows4_3_2 ++ rows4_3_3 ++ rows4_3_4,
  ([(4611686018427387903, 20282399932245113506913853636608, 9671401945231014970261504), (9893853625480922291891077119, 19648593823832995748522171039744, 623921926193193753133189169152), (10131339886871401579801175130111, 10149870386679085277270012592128, 1199330101183566876063563776), (20282409603651670423947251286015, 0, 0), (14889289932351326265773878427647, 5075558999150662294904763318272, 317560672149681863268609540096), (7127722569151300020482161557567, 2854692225193134528052457323520, 10299994809307235875412632404928), (18775049552713084659448156718147, 1427965044836701630591685673904, 79395006101884133907408893964), (14458750945224978999401717651840, 713363590175334145106374853198, 5110295068251357279439158780977), (17682541166625628922867735955604, 39769145104405705398193119561, 2560099291921635795681322210850), (18982475385200907425860168738368, 19903915291529719275604480165, 1280030303159233278811478067482), (19637394330141302061738195071784, 9951882087902250827292609554, 635063391422466111381763604677)]).toArray, 20282409603651670423947251286015⟩
private theorem pool4_3_eq :
    pool4_3 = Masked.prepare 3 (generate 3 vertices 4 0) := by
  decide +kernel

private def rows4_4_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1],
  [0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1],
  [0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0],
  [0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0],
  [0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0],
  [0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0],
  [0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0],
  [0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1],
  [0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0]
]
private def rows4_4_1 : List Row := [
  [0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 1, 0, 0, -1],
  [0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1],
  [0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1],
  [0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1],
  [0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0],
  [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0],
  [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0],
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1],
  [0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0],
  [0, 1, -1, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0]
]
private def rows4_4_2 : List Row := [
  [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1],
  [0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1],
  [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0],
  [0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1],
  [0, -1, -1, -1, 0, 0, 0, 0, 1, 0, 0],
  [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1],
  [1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1],
  [1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0],
  [1, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0],
  [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
  [1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0],
  [1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1],
  [1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0],
  [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0]
]
private def rows4_4_3 : List Row := [
  [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1],
  [1, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0],
  [1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
  [1, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [1, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1],
  [-1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0],
  [-1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1],
  [-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [-1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0],
  [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0],
  [-1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0],
  [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0],
  [-1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1]
]
private def rows4_4_4 : List Row := [
  [-1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [-1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1],
  [-1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0],
  [-1, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
  [-1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0],
  [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0]
]
private def pool4_4 : Masked.Pool := ⟨4, rows4_4_0 ++ rows4_4_1 ++ rows4_4_2 ++ rows4_4_3 ++ rows4_4_4,
  ([(1152921504606846975, 81129628743200124778755607494656, 9671405403995528790802432), (39604414571788813197132169215, 78594346734442204998029979680768, 2495687265592687884561893294080), (39257704352356683833258411032575, 40599486368682267448263867105280, 1272447693567730414266727006208), (59557145342986231996594945802239, 21569944618138821851423251890176, 2548453481627847770807451648), (81129638414606681695789005144063, 0, 0), (29776053192164117942475665195071, 10153664068070750671198889425920, 41199921154371813082114450523072), (54820294712266326738559114511427, 5709380708483976988008028193712, 20599962993856377969221862438924), (78097602282317365067600093682048, 2853452395387028662110639964750, 178583736902287966078271497265), (70749935800755715286221259622548, 159114301942932123916808790345, 10220588311908034285650936731170), (75929960958656552787338328991296, 79557150934572571544316285093, 5120120305015556336906359867674), (78549529431564154787984473010984, 39778499910575760638386899986, 2540330483131951147166145233093)]).toArray, 81129638414606681695789005144063⟩
private theorem pool4_4_eq :
    pool4_4 = Masked.prepare 4 (generate 4 vertices 4 0) := by
  decide +kernel

private def rows4_5_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1],
  [0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1],
  [0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0],
  [0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1],
  [0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0],
  [0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1],
  [0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0],
  [0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1],
  [0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1]
]
private def rows4_5_1 : List Row := [
  [0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1],
  [0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0],
  [0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, -1, 0, 0, 1, 0],
  [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, -1],
  [0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1],
  [0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0],
  [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0],
  [0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0],
  [0, 1, -1, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0]
]
private def rows4_5_2 : List Row := [
  [0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1],
  [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0],
  [0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 1],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0],
  [0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0],
  [0, -1, -1, -1, 0, 0, 0, 0, 1, 0, 0],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0],
  [1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1],
  [1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0],
  [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
  [1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1],
  [1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0]
]
private def rows4_5_3 : List Row := [
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0],
  [1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1],
  [1, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0],
  [1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1],
  [-1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0],
  [-1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [-1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0],
  [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0],
  [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0],
  [-1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0]
]
private def rows4_5_4 : List Row := [
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [-1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [-1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1],
  [-1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0],
  [-1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
  [-1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0]
]
private def pool4_5 : Masked.Pool := ⟨5, rows4_5_0 ++ rows4_5_1 ++ rows4_5_2 ++ rows4_5_3 ++ rows4_5_4,
  ([(4611686018427387903, 81129619071793567861722209845248, 19342808502148048367910912), (79208838586004749004081987583, 76059055054280034424755144622080, 4991374521740642522029778534400), (78515718331502576412902661554175, 69334331318871560398668038144, 2544585751785233722487675551744), (36721658382010978880372790526975, 43140048809861482831992994103296, 1267931222734219983423220513792), (59554330918522825931040565003327, 21570176739043166280770099641088, 5130757040689483978340499648), (81129638414606681695789005144063, 0, 0), (29772358609645046945394787301379, 10156062656028507191547088880880, 41201217148933127558847128961804), (54784839286174429466852836186432, 5704583730985840381541470446734, 20640215397446411847394698510897), (80631365729204953001272105619092, 319389136074426085055550197833, 178883549327302609461349327138), (70749123382054630882330315384128, 159771976339954413721824135717, 10220743056212096399736865624218), (75969227009934032219545459913384, 79905180010325850241466728722, 5080506224662323626002078501957)]).toArray, 81129638414606681695789005144063⟩
private theorem pool4_5_eq :
    pool4_5 = Masked.prepare 5 (generate 5 vertices 4 0) := by
  decide +kernel

private def rows4_6_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1],
  [0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1],
  [0, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0],
  [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0],
  [0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0],
  [0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1],
  [0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1],
  [0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0],
  [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0]
]
private def rows4_6_1 : List Row := [
  [0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 1, 0, 0, -1],
  [0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1],
  [0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  [0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, -1],
  [0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1],
  [0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0],
  [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0],
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1],
  [0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0]
]
private def rows4_6_2 : List Row := [
  [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0],
  [0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1],
  [0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1],
  [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 1],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0],
  [0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0],
  [0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1],
  [0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0],
  [0, -1, -1, -1, 0, 0, 0, 0, 1, 0, 0],
  [1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0],
  [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1],
  [1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0],
  [1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1],
  [1, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0],
  [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0],
  [1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0]
]
private def rows4_6_3 : List Row := [
  [1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1],
  [1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0],
  [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1],
  [1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1],
  [-1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0],
  [-1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1],
  [-1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [-1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0],
  [-1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0]
]
private def rows4_6_4 : List Row := [
  [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0],
  [-1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0],
  [-1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [-1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [-1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1],
  [-1, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
  [-1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
  [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0]
]
private def pool4_6 : Masked.Pool := ⟨6, rows4_6_0 ++ rows4_6_1 ++ rows4_6_2 ++ rows4_6_3 ++ rows4_6_4,
  ([(18446744073709551615, 1298074059891201996460089719914496, 154742486463928460652838912), (1267496008820599436785997578239, 1216944728543771942498284892848128, 79861990081114365197553191878656), (607214462299504379769062186549247, 650146379104992746106826675716096, 40713373229209781256735220039680), (1236504222186505999347289374589951, 41206110909879536860100268359680, 20363881537321370925234439355392), (942808730841091934379074697399311, 345122847015720253385077591929728, 10142636776894719368471792975984), (476356056555570039100412504469507, 172640643245681790809853813329016, 649077514832455077222357764506500), (1298074214633706907132624082305023, 0, 0), (886660615823597516629975392236976, 81170500735531990492453012523078, 330243098074577400010195677544969), (1127881584241281167155381631391888, 5071226520673500436176235406885, 165121403871752239541066215506250), (1294087885690981026033112421287500, 2555265402696106552574230204689, 1431063540029774546937430812834), (1215664234154870334200576578775904, 1277863756705032420512283918474, 81132116722131540511535219610645)]).toArray, 1298074214633706907132624082305023⟩
private theorem pool4_6_eq :
    pool4_6 = Masked.prepare 6 (generate 6 vertices 4 0) := by
  decide +kernel

private def rows4_7_0 : List Row := [
  [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0],
  [0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0],
  [0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1],
  [0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1],
  [0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1],
  [0, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1],
  [0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1]
]
private def rows4_7_1 : List Row := [
  [0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1],
  [0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0],
  [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, -1, 0, 0, 1, 0],
  [0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, -1],
  [0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1],
  [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0],
  [0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1],
  [0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0],
  [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0]
]
private def rows4_7_2 : List Row := [
  [0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1],
  [0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0],
  [0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 1],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0],
  [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0],
  [0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0],
  [0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1],
  [0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0],
  [0, -1, -1, -1, 0, 0, 0, 0, 1, 0, 0],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0],
  [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1],
  [1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0],
  [1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0],
  [1, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0],
  [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
  [1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0]
]
private def rows4_7_3 : List Row := [
  [1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0],
  [1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0],
  [1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0],
  [1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
  [1, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [1, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0],
  [-1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1],
  [-1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0],
  [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0]
]
private def rows4_7_4 : List Row := [
  [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0],
  [-1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [-1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [-1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0],
  [-1, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
  [-1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0],
  [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0]
]
private def pool4_7 : Masked.Pool := ⟨7, rows4_7_0 ++ rows4_7_1 ++ rows4_7_2 ++ rows4_7_3 ++ rows4_7_4,
  ([(18446744073709551615, 1298074059891201996460089719914496, 154742486463928460652838912), (1267496008820599436734457970687, 1216944728543771943061234846269440, 79861990081114364634654778064896), (607214462299504380329864656322559, 650146379104992745561417502949376, 40713373229209781241341923033088), (912619802713499559066034005607423, 365090839268044574706519013031936, 20363572652162773360071063665664), (1266971686788036328138486802648079, 20921206044576113353300490875776, 10181321801094465640836788781168), (471165828563202196109083967631504, 172799109204651539256462636239980, 654109276865853171767077478433539), (887136758515173705503157004973920, 86398311845471536779186165778451, 324539144273061664850280911552652), (1298074214633706907132624082305023, 0, 0), (1132614857631349857883111200280869, 21050132769695578711180518482, 165438306869587353670801701505672), (1212818824145655601556797260418192, 2536232226962191976391581635113, 82719158261089113599435240251718), (1296635571136980768028401428425290, 1277708864301878839723931369860, 160934632424260264498722509873)]).toArray, 1298074214633706907132624082305023⟩
private theorem pool4_7_eq :
    pool4_7 = Masked.prepare 7 (generate 7 vertices 4 0) := by
  decide +kernel

private def rows4_8_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1],
  [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, -1, 1, 0, 0, 1, -1],
  [0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 0, 1, -1],
  [0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 1, -1],
  [0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0],
  [0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1],
  [0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0],
  [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0]
]
private def rows4_8_1 : List Row := [
  [0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 1, 0, 0, -1],
  [0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 1, -1],
  [0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, -1, 0, 0, 1, 0],
  [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, -1],
  [0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0],
  [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0],
  [0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1],
  [0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 1, -1, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0]
]
private def rows4_8_2 : List Row := [
  [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0],
  [0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0],
  [0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 1],
  [0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1],
  [0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0],
  [0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0],
  [0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1],
  [0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0],
  [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1],
  [1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0],
  [1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1],
  [1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0],
  [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1]
]
private def rows4_8_3 : List Row := [
  [1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0],
  [1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0],
  [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0],
  [1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1],
  [1, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0],
  [1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [1, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1],
  [-1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0],
  [-1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1],
  [-1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0]
]
private def rows4_8_4 : List Row := [
  [-1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0],
  [-1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0],
  [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0],
  [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0],
  [-1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 0, 1, -1],
  [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1],
  [-1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0],
  [-1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
  [-1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0],
  [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0]
]
private def pool4_8 : Masked.Pool := ⟨8, rows4_8_0 ++ rows4_8_1 ++ rows4_8_2 ++ rows4_8_3 ++ rows4_8_4,
  ([(18446744073709551615, 20769186815169290871431847867318272, 618970001195946063740010496), (10140586134019200681488479682559, 20120150936121088591946951130349568, 638895911884202721493545706848256), (10050012872151315284191590495551487, 10393467581039618509337556286439424, 325706980948376720592838534889472), (15084331098325163400081147685766143, 5521945590611739717261693625008128, 162910745202407396779144006106112), (17929281569066751901136958251961359, 2758447397625942162299668584756096, 81458467446616450685358480162928), (10259550510555162252506787077338259, 84318615514956917512246723102824, 10425318308069191344102951516439300), (14216378937050076309598061047519520, 1340223618852569642910425903801430, 5212584878236664561613498365559433), (17498398800740983435228945788326188, 669487878003403408370694326849041, 2601300755394923670522345201705154), (20769187434139310514121985316880383, 0, 0), (19458311671259088046124656689473088, 85428143450111962352413905061, 1310790334736772356034976213502234), (20108718559553284808438202676112080, 10144299956590621286286036730122, 650324574629435084397496604038181)]).toArray, 20769187434139310514121985316880383⟩
private theorem pool4_8_eq :
    pool4_8 = Masked.prepare 8 (generate 8 vertices 4 0) := by
  decide +kernel

private def rows4_9_0 : List Row := [
  [0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1],
  [0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 1, 1, 0, -1],
  [0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0],
  [0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1],
  [0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1],
  [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 1],
  [0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 1],
  [0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1],
  [0, 0, 0, -1, 0, 1, 0, 0, 1, 0, -1],
  [0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0],
  [0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1],
  [0, 0, 1, 0, -1, 0, 0, 0, -1, 0, 1]
]
private def rows4_9_1 : List Row := [
  [0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0],
  [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 1, 0, 0, -1],
  [0, 0, -1, 0, 1, 0, 0, 0, 1, 0, -1],
  [0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0],
  [0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, -1, 0, 0, 0, 1],
  [0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1],
  [0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, -1],
  [0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1],
  [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0],
  [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0],
  [0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1],
  [0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0]
]
private def rows4_9_2 : List Row := [
  [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0],
  [0, 1, -1, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0],
  [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0],
  [0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1],
  [0, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1],
  [0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 0, 0, 0, 1, 0, -1],
  [0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0],
  [0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 1],
  [0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0],
  [0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0],
  [0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, 0, -1, 0, 0, 0, 0, 1],
  [0, -1, -1, -1, 0, 0, 0, 0, 1, 0, 0],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1],
  [1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1],
  [1, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0]
]
private def rows4_9_3 : List Row := [
  [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1],
  [1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0],
  [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0],
  [1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, -1],
  [1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [1, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1],
  [-1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0]
]
private def rows4_9_4 : List Row := [
  [-1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1],
  [-1, 0, 1, 0, 0, 0, 0, 0, 1, 0, -1],
  [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0],
  [-1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0],
  [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0],
  [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0],
  [-1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 1],
  [-1, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
  [-1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0],
  [-1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0],
  [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0]
]
private def pool4_9 : Masked.Pool := ⟨9, rows4_9_0 ++ rows4_9_1 ++ rows4_9_2 ++ rows4_9_3 ++ rows4_9_4,
  ([(295147905179352825855, 83076744784797084914966841671024640, 4951759861993615920243671040), (40559869864702690651148780568575, 80480606181679028067305505616297984, 2555583685013511298531286870654976), (40199891773788234753247161165545471, 41573871563307605167404654744567808, 1302986399461402135836125357408256), (60337480982439871942260315043922943, 22087624525696561333799741766434816, 651644228420808780427884457163776), (71707145070058945775207567195577359, 11043772648767872661423065435005824, 325832017730423619857308636938352), (35856031044061870388055040589390992, 5519430290031546000477906507176044, 41701288402463825667954994170954499), (62057512785427095221043491970361637, 168597704067093210667549638808658, 20850639247063053624776899658351240), (69953347135543989630620599948056720, 2677951594145015178766019778848291, 10445451006868237247101321540616524), (77833251595542540993208469052048960, 40901543828142058530727994853657, 5202596597186559004748744220618918), (83076749736557242056487941267521535, 0, 0), (80475278162615905796728674506830698, 173314033386720395605013889156, 2601298259907949539363661746801681)]).toArray, 83076749736557242056487941267521535⟩
private theorem pool4_9_eq :
    pool4_9 = Masked.prepare 9 (generate 9 vertices 4 0) := by
  decide +kernel

private def rows4_10_0 : List Row := [
  [0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0],
  [0, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0],
  [0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0],
  [0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0],
  [0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 1, -1, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 1, 1, 0, -1, 0],
  [0, 0, 0, 0, -1, 1, 0, 0, 1, -1, 0],
  [0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0],
  [0, 0, 0, 1, 0, -1, 0, -1, 0, 1, 0],
  [0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 1, -1, 0, -1, 1, 0, 0, 0],
  [0, 0, 0, 1, -1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 0],
  [0, 0, 0, -1, 0, 1, 1, 0, -1, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 1, -1, 0],
  [0, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0]
]
private def rows4_10_1 : List Row := [
  [0, 0, 0, -1, 1, 0, 1, -1, 0, 0, 0],
  [0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, 0, -1, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, -1, 0, 1, 0, 0],
  [0, 0, 1, 0, -1, -1, 0, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 0],
  [0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0],
  [0, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 0, 1, 0, -1, 0],
  [0, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0],
  [0, 0, -1, 0, 1, 1, 0, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0],
  [0, 0, -1, 1, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 0],
  [0, 0, -1, 1, 0, 1, -1, 0, 0, 0, 0],
  [0, 0, -1, 1, 1, -1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, -1, 0, -1, 0, 0, 1, 0],
  [0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0],
  [0, 1, 0, -1, 0, 0, 0, -1, 0, 1, 0],
  [0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0]
]
private def rows4_10_2 : List Row := [
  [0, 1, 0, -1, 0, -1, 0, 1, 0, 0, 0],
  [0, 1, 0, -1, -1, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0],
  [0, 1, -1, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0],
  [0, 1, -1, 0, 0, 0, -1, 1, 0, 0, 0],
  [0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0],
  [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0],
  [0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0],
  [0, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 0, 0, 1, 0, -1, 0],
  [0, -1, 0, 1, 0, 0, 1, 0, -1, 0, 0],
  [0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0],
  [0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0],
  [0, -1, 1, 0, 0, 0, 0, 0, 1, -1, 0],
  [0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, -1, 1, 0, 0, 0, 1, -1, 0, 0, 0],
  [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0],
  [0, -1, 1, 0, 1, -1, 0, 0, 0, 0, 0],
  [0, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0],
  [0, -1, -1, 0, -1, 0, 0, 0, 0, 1, 0],
  [0, -1, -1, -1, 0, 0, 0, 0, 1, 0, 0]
]
private def rows4_10_3 : List Row := [
  [1, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0],
  [1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0],
  [1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0],
  [1, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0],
  [1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0],
  [1, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0],
  [1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1, 0, 0],
  [1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0],
  [1, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0],
  [1, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, -1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, -1, 1, 0],
  [1, -1, 0, 0, 0, 0, 0, -1, 1, 0, 0],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0],
  [1, -1, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0],
  [1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0]
]
private def rows4_10_4 : List Row := [
  [1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 1, 1, 0, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 0],
  [-1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0],
  [-1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0],
  [-1, 0, 0, -1, -1, 0, 0, 0, 0, 1, 0],
  [-1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0],
  [-1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 0],
  [-1, 0, 1, 0, 0, 1, 0, -1, 0, 0, 0],
  [-1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0],
  [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0],
  [-1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0],
  [-1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0],
  [-1, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0],
  [-1, 1, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [-1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0],
  [-1, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0],
  [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0],
  [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0],
  [-1, -1, 0, 0, 0, 0, -1, 0, 0, 1, 0],
  [-1, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
  [-1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0]
]
private def rows4_10_5 : List Row := [
  [-1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0],
  [-1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0]
]
private def pool4_10 : Masked.Pool := ⟨10, rows4_10_0 ++ rows4_10_1 ++ rows4_10_2 ++ rows4_10_3 ++ rows4_10_4 ++ rows4_10_5,
  ([(4722366482869645213695, 5316911824683338463086553054033477632, 158456320306162192317442686976), (1297915796989582239660293125832703, 5150758640884938718823799764268613632, 164855426457735190551768183726931968), (2574086158335369961147494641786945535, 2659591885773278996082352751177105408, 83233939031014534385380848157327360), (3862333823142608742474878668010176511, 1412956357563549082708599708041871360, 41621802433505666431749865069330432), (4589621318577866350411203959214620735, 706479446432389526979048280740019200, 20811218129407614224976001166738368), (2294730717434646401067927766697444419, 353319585822980932471957238558802864, 2668861679882036158075343235865131020), (3805902559153809977110643731548297600, 176578663273073507594413432373543502, 1334430760712780006910171077199537201), (4643833874600374160482521609088370836, 5213849551174758146953325670719817, 667864258988114572985753306362287650), (4980375464171821384231992032887596608, 2606924774982916742346715928006821, 333929594192859190640889492305774874), (5149290067624489668158563874723771176, 1303620224855911987872380901919762, 166318295290317911468791985495687365), (5316911983139663491615228241121378303, 0, 0)]).toArray, 5316911983139663491615228241121378303⟩
private theorem pool4_10_eq :
    pool4_10 = Masked.prepare 10 (generate 10 vertices 4 0) := by
  decide +kernel


private def pools4 : Vertex → Masked.Pool
  | 0 => pool4_0
  | 1 => pool4_1
  | 2 => pool4_2
  | 3 => pool4_3
  | 4 => pool4_4
  | 5 => pool4_5
  | 6 => pool4_6
  | 7 => pool4_7
  | 8 => pool4_8
  | 9 => pool4_9
  | 10 => pool4_10

private theorem pools4_eq (v : Vertex) :
    pools4 v = Masked.prepare v (generate v vertices 4 0) := by
  fin_cases v
  · exact pool4_0_eq
  · exact pool4_1_eq
  · exact pool4_2_eq
  · exact pool4_3_eq
  · exact pool4_4_eq
  · exact pool4_5_eq
  · exact pool4_6_eq
  · exact pool4_7_eq
  · exact pool4_8_eq
  · exact pool4_9_eq
  · exact pool4_10_eq

private def fastPools (high : Vertex) : List Masked.Pool :=
  order.map fun v => if v = high then pools4 v else pools3 v

private theorem fastPools_eq (high : Vertex) : fastPools high =
    order.map (fun v => Masked.prepare v (domain high v)) := by
  unfold fastPools
  apply List.map_congr_left
  intro v _
  by_cases hv : v = high
  · simp [domain, hv, pools4_eq]
  · simp [domain, hv, pools3_eq]

private theorem case0 :
    (Masked.search 11 (fastPools 0)).all disconnected = true := by
  decide +kernel

private theorem case1 :
    (Masked.search 11 (fastPools 1)).all disconnected = true := by
  decide +kernel

private theorem case2 :
    (Masked.search 11 (fastPools 2)).all disconnected = true := by
  decide +kernel

private theorem case3 :
    (Masked.search 11 (fastPools 3)).all disconnected = true := by
  decide +kernel

private theorem case4 :
    (Masked.search 11 (fastPools 4)).all disconnected = true := by
  decide +kernel

private theorem case5 :
    (Masked.search 11 (fastPools 5)).all disconnected = true := by
  decide +kernel

private theorem case6 :
    (Masked.search 11 (fastPools 6)).all disconnected = true := by
  decide +kernel

private theorem case7 :
    (Masked.search 11 (fastPools 7)).all disconnected = true := by
  decide +kernel

private theorem case8 :
    (Masked.search 11 (fastPools 8)).all disconnected = true := by
  decide +kernel

private theorem case9 :
    (Masked.search 11 (fastPools 9)).all disconnected = true := by
  decide +kernel

private theorem case10 :
    (Masked.search 11 (fastPools 10)).all disconnected = true := by
  decide +kernel

private theorem masked_certificate (high : Vertex) :
    (Masked.enumerate high).all disconnected = true := by
  change (Masked.search 11 (order.map (fun v => Masked.prepare v (domain high v)))).all _ = true
  rw [← fastPools_eq]
  fin_cases high
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10

private theorem enumeration_certificate (high : Vertex) :
    (enumerate high).all disconnected = true := by
  rw [← Masked.enumerate_eq high]
  exact masked_certificate high

end
end Rows

/-- The minimum arc count of a connected DDMOG of order 11 is 18. -/
theorem connectedArcCounts11_isLeast :
    let count := fun D : Digraph (Fin 11) => edgeCount D
    IsLeast {m : ℕ | ∃ (D : Digraph (Fin 11)) (f : Fin 11 → ℤ),
      Std.Asymm D.Adj ∧ D.toSimpleGraphInclusive.Connected ∧
        IsDDMLabeling D f ∧ count D = m} 18 := by
  refine ⟨⟨witness, labels, witness_oriented, witness_connected, witness_ddm, witness_edges⟩, ?_⟩
  rintro _ ⟨D, f, hasymm, hconn, hlabel, rfl⟩
  exact eighteen_le_edgeCount_of_certificate Rows.enumeration_certificate
    (Fintype.card_fin 11) hasymm hconn hlabel

end DDMOGOrder11
