/- Adapted from The Omega Institute's DDMOGSparsest11, Apache-2.0.
   Pinned source: the-omega-institute/trureturing at 319003fd4fb142c40fd66dcc33ac1295944461b1,
   D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest11.lean.
   The graph reduction, search completeness and 18-arc witness are adapted
   from that source. The concrete search uses packed rows and kernel-checked pools. -/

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
private abbrev Row := Nat
private abbrev Assignment := List (Vertex × Row)
private abbrev Pools := List (Vertex × List Row)

private def vertices : List Vertex := List.finRange 11

private theorem mem_vertices (v : Vertex) : v ∈ vertices := by
  simp [vertices]

/-- A signed row has one base-four digit per vertex. The low digit comes first. -/
private def digit (s : ℤ) : Nat := if s = 0 then 0 else if s = 1 then 1 else 2

private def prepend (s : ℤ) (r : Row) : Row := digit s + 4 * r

private def digitAt (r : Row) (i : Nat) : Nat := r / 4 ^ i % 4

private def entry (r : Row) (u : Vertex) : ℤ :=
  match digitAt r u.val with
  | 0 => 0
  | 1 => 1
  | _ => -1

private theorem digit_lt (s : ℤ) : digit s < 4 := by
  unfold digit
  split <;> first | decide | (split <;> decide)

private theorem digitAt_prepend_zero (s : ℤ) (r : Row) :
    digitAt (prepend s r) 0 = digit s := by
  simp [digitAt, prepend, Nat.mod_eq_of_lt (digit_lt s)]

private theorem digitAt_prepend_succ (s : ℤ) (r : Row) (i : Nat) :
    digitAt (prepend s r) (i + 1) = digitAt r i := by
  unfold digitAt prepend
  rw [Nat.pow_succ, Nat.mul_comm (4 ^ i) 4, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by decide : 0 < 4),
    Nat.div_eq_of_lt (digit_lt s), Nat.zero_add]

private def pack (xs : List ℤ) : Row := xs.foldr prepend 0

private theorem digitAt_pack (xs : List ℤ) (i : Nat) (h : i < xs.length) :
    digitAt (pack xs) i = digit xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons s xs ih =>
    change digitAt (prepend s (pack xs)) i = _
    cases i with
    | zero => exact digitAt_prepend_zero s (pack xs)
    | succ i =>
      rw [digitAt_prepend_succ]
      exact ih i (Nat.lt_of_succ_lt_succ h)


private def val (u : Vertex) : ℤ := (u.val : ℤ) + 1

private def Degree (vs : List Vertex) (r : Vertex → ℤ) : Nat :=
  vs.countP (fun u => r u != 0)

private def Balance (vs : List Vertex) (r : Vertex → ℤ) : ℤ :=
  (vs.map fun u => val u * r u).sum

/-- The six odd labels have even total degree, since at every vertex the
weighted balance forces an even number of odd neighbours. -/
private def oddLabels : Finset Vertex := Finset.univ.filter (fun u => u.val % 2 = 0)

private theorem high_not_odd (a : Vertex → Vertex → ℤ) (high : Vertex)
    (hsigns : ∀ v u, a v u = 0 ∨ a v u = 1 ∨ a v u = -1)
    (hskew : ∀ v u, a v u = -a u v)
    (hdeg : ∀ v, Degree vertices (a v) = if v = high then 4 else 3)
    (hbal : ∀ v, Balance vertices (a v) = 0) : high ∉ oddLabels := by
  let incidence (v u : Vertex) : ℤ := if a v u = 0 then 0 else 1
  have hsymm (v u : Vertex) : incidence v u = incidence u v := by
    simp only [incidence, hskew v u, neg_eq_zero]
  have hlabel (u : Vertex) : val u % 2 = if u ∈ oddLabels then 1 else 0 := by
    simp only [val, oddLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> omega
  have hrow (v : Vertex) : 2 ∣ ∑ u ∈ oddLabels, incidence v u := by
    have hterm (u : Vertex) :
        2 ∣ val u * a v u - (if u ∈ oddLabels then incidence v u else 0) := by
      have hp := hlabel u
      rcases hsigns v u with h | h | h <;> by_cases hu : u ∈ oddLabels <;>
        simp [incidence, h, hu] at hp ⊢ <;> omega
    have hdvd := Finset.dvd_sum (s := (Finset.univ : Finset Vertex)) fun u _ => hterm u
    have hz := hbal v
    rw [Balance, vertices, ← List.sum_toFinset _ (List.nodup_finRange 11),
      List.toFinset_finRange] at hz
    rw [Finset.sum_sub_distrib, hz, zero_sub, dvd_neg] at hdvd
    rw [oddLabels, Finset.sum_filter]
    simpa only [oddLabels, Finset.mem_filter, Finset.mem_univ, true_and] using hdvd
  have hdegree (v : Vertex) : ∑ u, incidence v u = if v = high then 4 else 3 := by
    have hp : (fun u => a v u != 0) = (fun u => decide (a v u ≠ 0)) := by
      funext u
      by_cases hz : a v u = 0 <;> simp [hz]
    have hd : Degree vertices (a v) =
        (Finset.univ.filter (fun u => a v u ≠ 0)).card := by
      rw [Degree, hp, vertices, ← List.Nodup.card_eq_countP (List.nodup_finRange 11)]
      simp
    calc
      _ = ∑ u, if a v u ≠ 0 then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hz : a v u = 0 <;> simp [incidence, hz]
      _ = ((Finset.univ.filter (fun u => a v u ≠ 0)).card : ℤ) := by
        rw [← Finset.sum_filter]
        simp
      _ = _ := by rw [← hd, hdeg]; split <;> rfl
  have htot : 2 ∣ ∑ u ∈ oddLabels, ∑ v, incidence u v := by
    rw [show (∑ u ∈ oddLabels, ∑ v, incidence u v) =
        ∑ u ∈ oddLabels, ∑ v, incidence v u from
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsymm u v]
    rw [Finset.sum_comm]
    exact Finset.dvd_sum fun v _ => hrow v
  intro hh
  simp_rw [hdegree] at htot
  have hsum : ∑ u ∈ oddLabels, (if u = high then 4 else 3 : ℤ) = 19 := by
    calc
      _ = ∑ u ∈ oddLabels, (3 + if u = high then 1 else 0 : ℤ) := by
        apply Finset.sum_congr rfl
        intro u _
        split <;> rfl
      _ = 19 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', show (if high ∈ oddLabels then (1 : ℤ) else 0) = 1 by simp [hh]]
        have hc : ∑ _ ∈ oddLabels, (3 : ℤ) = 18 := by decide +kernel
        rw [hc]
        rfl
  rw [hsum] at htot
  omega

private def signs (v u : Vertex) (k : Nat) : List ℤ :=
  if u = v ∨ k = 0 then [0] else [0, 1, -1]

/-- Fill coordinates, keeping the residual support size and weighted sum. -/
private def generate (v : Vertex) : List Vertex → Nat → ℤ → List Row
  | [], k, w => if k = 0 ∧ w = 0 then [0] else []
  | u :: us, k, w =>
    (signs v u k).flatMap fun s =>
      (generate v us (k - if s = 0 then 0 else 1) (w - val u * s)).map (prepend s)

private theorem generate_complete (v : Vertex) (r : Vertex → ℤ)
    (hr : ∀ u, r u = 0 ∨ r u = 1 ∨ r u = -1) (hdiag : r v = 0)
    (vs : List Vertex) :
    pack (vs.map r) ∈ generate v vs (Degree vs r) (Balance vs r) := by
  induction vs with
  | nil => simp [generate, Degree, Balance, pack]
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
    change prepend (r u) (pack (us.map r)) ∈ _
    simp only [generate, List.mem_flatMap]
    refine ⟨r u, hsign, List.mem_map.mpr ⟨pack (us.map r), ?_, rfl⟩⟩
    rwa [hd, Nat.add_sub_cancel, hw, add_sub_cancel_left]

private def row (r : Vertex → ℤ) : Row := pack (vertices.map r)

private theorem entry_row (r : Vertex → ℤ) (u : Vertex)
    (hsign : r u = 0 ∨ r u = 1 ∨ r u = -1) : entry (row r) u = r u := by
  have h : u.val < (vertices.map r).length := by simp [vertices]
  rw [entry, row, digitAt_pack _ _ h]
  have he : (vertices.map r)[u.val] = r u := by simp [vertices]
  rw [he]
  rcases hsign with h | h | h <;> rw [h] <;> decide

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
    (hsigns : ∀ v u, a v u = 0 ∨ a v u = 1 ∨ a v u = -1)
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
          by simp [compatible, entry_row _ _ (hsigns _ _), hskew u v]⟩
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

/-- Each order covers all labels. Choosing restrictive rows first prunes the search. -/
private def order (high : Vertex) : List Vertex :=
  match high.val with
  | 1 => [5, 2, 8, 6, 9, 4, 1, 0, 3, 7, 10]
  | 3 => [5, 2, 8, 10, 0, 1, 6, 4, 9, 3, 7]
  | 9 => [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9]
  | _ => vertices

private theorem mem_order (high v : Vertex) : v ∈ order high := by
  have hall : ∀ high v : Vertex, v ∈ order high := by decide +kernel
  exact hall high v

private def enumerate (high : Vertex) : List Assignment :=
  search 11 ((order high).map fun v => (v, domain high v))

/-- Every complete signed assignment satisfying the local constraints and skew symmetry occurs. -/
private theorem enumerate_complete (a : Vertex → Vertex → ℤ) (high : Vertex)
    (hsigns : ∀ v u, a v u = 0 ∨ a v u = 1 ∨ a v u = -1)
    (hdiag : ∀ v, a v v = 0) (hskew : ∀ v u, a v u = -a u v)
    (hdeg : ∀ v, Degree vertices (a v) = if v = high then 4 else 3)
    (hbal : ∀ v, Balance vertices (a v) = 0) :
    (order high).map (fun v => (v, row (a v))) ∈ enumerate high := by
  unfold enumerate
  rw [show (order high).map (fun v => (v, row (a v))) =
      ((order high).map fun v => (v, domain high v)).map (fun p => (p.1, row (a p.1)))
    by simp [List.map_map, Function.comp_def]]
  apply search_complete a hsigns hskew 11
  · fin_cases high <;> decide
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
  search 11 ((order high).map fun v => prepare v (domain high v))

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
    ∃ (e : V ≃ Vertex) (high : Vertex) (g : Assignment), high ∉ oddLabels ∧ g ∈ enumerate high ∧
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
  refine ⟨e, e w, (order (e w)).map (fun v => (v, row (a v))),
    high_not_odd a (e w) hsign hskew hdegree' hbalance,
    enumerate_complete a (e w) hsign hdiag hskew hdegree' hbalance, ?_⟩
  intro v
  refine ⟨row (a (e v)), List.mem_map.mpr ⟨e v, mem_order (e w) (e v), rfl⟩, ?_⟩
  intro u
  rw [entry_row _ _ (hsign _ _)]
  simpa [a] using signed_ne_zero_iff hasymm v u

open Classical in
/-- A certificate excluding connected signed assignments excludes every 17-arc graph. -/
private theorem eighteen_le_edgeCount_of_certificate
    (certificate : ∀ high, high ∉ oddLabels → (enumerate high).all disconnected = true) {D : Digraph V} {f : V → ℤ}
    (hcard : Fintype.card V = 11) (hasymm : Std.Asymm D.Adj)
    (hconn : D.toSimpleGraphInclusive.Connected) (hlabel : IsDDMLabeling D f) :
    18 ≤ edgeCount D := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdegree (v : V) := hconn.preconnected.degree_pos_of_nontrivial v
  have hlower := (three_mul_card_le_two_mul_edgeCount D f hasymm hlabel hdegree).1
  by_contra! hsmall
  have hcount : edgeCount D = 17 := by omega
  obtain ⟨e, high, g, heven, hg, hrows⟩ :=
    seventeen_arcs_yields_signed_rows hcard hasymm hdegree hlabel hcount
  have hdisc := List.all_eq_true.mp (certificate high heven) g hg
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
private def rows3_0_0 : List Row := [2098432, 1051136, 2101312, 525376, 131392, 1056896, 264320, 66176, 2113552, 528400, 132112, 33040, 8272, 1081376, 270368, 67616, 16928, 4256, 2162692, 540676, 135172, 33796, 8452, 2116]
private def rows3_0_1 : List Row := [532, 1179656, 294920, 73736, 18440, 4616, 1160, 296]
private def pool3_0 : Masked.Pool := ⟨0, rows3_0_0 ++ rows3_0_1,
  ([(4294967295, 0, 0), (262143, 4261412864, 33292288), (2130444543, 2147737600, 16785152), (3212701443, 1073873120, 8392732), (1589573484, 553713794, 2151680017), (2942270388, 276856898, 1075840009), (3618483675, 138432544, 538051076), (3956725503, 69216256, 269025536), (4125850479, 34604048, 134512768), (4227317175, 524808, 67125312), (4261142232, 262405, 33562658)]).toArray, 4294967295⟩
private theorem pool3_0_eq :
    pool3_0 = Masked.prepare 0 (generate 0 vertices 3 0) := by
  decide +kernel

private def rows3_1_0 : List Row := [2098432, 1051136, 2101312, 525376, 131392, 1056896, 264320, 66176, 2113552, 528400, 132112, 33040, 8272, 1081376, 270368, 67616, 16928, 4256, 2359297, 589825, 147457, 36865, 9217, 2305]
private def rows3_1_1 : List Row := [577, 145, 1572866, 393218, 98306, 24578, 6146, 1538, 386, 98]
private def pool3_1 : Masked.Pool := ⟨1, rows3_1_0 ++ rows3_1_1,
  ([(262143, 17112760320, 66846720), (17179869183, 0, 0), (8556118271, 8590188544, 33562368), (4244500227, 4328653024, 8606715932), (10712184684, 2164326530, 4303357969), (13946026932, 1082163266, 2151678985), (15562812891, 541085728, 1075970564), (16371341055, 270542848, 537985280), (16775609199, 135267344, 268992640), (16977739191, 67633672, 134496320), (17112489688, 262405, 67117090)]).toArray, 17179869183⟩
private theorem pool3_1_eq :
    pool3_1 = Masked.prepare 1 (generate 1 vertices 3 0) := by
  decide +kernel

private def rows3_2_0 : List Row := [2098432, 1051136, 2101312, 525376, 131392, 1056896, 264320, 66176, 2162692, 540676, 135172, 33796, 8452, 2116, 1179656, 294920, 73736, 18440, 4616, 1160, 2359297, 589825, 147457, 36865]
private def rows3_2_1 : List Row := [9217, 2305, 577, 1572866, 393218, 98306, 24578, 6146, 1538, 386]
private def pool3_2 : Masked.Pool := ⟨2, rows3_2_0 ++ rows3_2_1,
  ([(1048575, 17045651456, 133169152), (17178820863, 1032192, 16128), (17179869183, 0, 0), (8522292995, 8590459104, 67117084), (4194037612, 4362338434, 8623493137), (10686420916, 2181177410, 4312270857), (13933145051, 1090588704, 2156135428), (15556507135, 545294336, 1078067712), (16368188015, 272647184, 539033984), (16774036919, 136315400, 269516864), (17044586200, 1048837, 134234146)]).toArray, 17179869183⟩
private theorem pool3_2_eq :
    pool3_2 = Masked.prepare 2 (generate 2 vertices 3 0) := by
  decide +kernel

private def rows3_3_0 : List Row := [2098432, 1051136, 2113552, 528400, 132112, 33040, 1081376, 270368, 67616, 16928, 2162692, 540676, 135172, 33796, 8452, 532, 1179656, 294920, 73736, 18440, 4616, 296, 2359297, 589825]
private def rows3_3_1 : List Row := [147457, 36865, 9217, 2305, 37, 1572866, 393218, 98306, 24578, 6146, 1538, 26]
private def pool3_3 : Masked.Pool := ⟨3, rows3_3_0 ++ rows3_3_1,
  ([(4194303, 68182605824, 532676608), (34087109631, 34363867136, 268499968), (34089171971, 270533568, 34359771196), (68719476735, 0, 0), (51402194396, 17180951042, 136331297), (42747813612, 8724676866, 17246986257), (55732580215, 4362354816, 8624541704), (62226027931, 2181177440, 4312271364), (65472752367, 1090588688, 2156135680), (67096147831, 545261576, 1078067328), (68178344888, 4195333, 536936514)]).toArray, 68719476735⟩
private theorem pool3_3_eq :
    pool3_3 = Masked.prepare 3 (generate 3 vertices 3 0) := by
  decide +kernel

private def rows3_4_0 : List Row := [2101312, 525376, 1056896, 264320, 2113552, 528400, 132112, 8272, 1081376, 270368, 67616, 4256, 2162692, 540676, 135172, 33796, 2116, 1179656, 294920, 73736, 18440, 1160, 2359297, 589825]
private def rows3_4_1 : List Row := [147457, 36865, 9217, 145, 37, 1572866, 393218, 98306, 24578, 6146, 98, 26]
private def pool3_4 : Masked.Pool := ⟨4, rows3_4_0 ++ rows3_4_1,
  ([(4194303, 68182605824, 532676608), (34087112703, 34363801600, 268562432), (16777211919, 17448308480, 34493956336), (51403224944, 136316940, 17179934851), (68719476735, 0, 0), (60059188149, 8591049736, 69238850), (55733368154, 4362601092, 8623507489), (62225342191, 2181333248, 4312801296), (65472408511, 1090666560, 2156401664), (67096010197, 545267746, 1078198792), (68178276074, 4198417, 537002244)]).toArray, 68719476735⟩
private theorem pool3_4_eq :
    pool3_4 = Masked.prepare 4 (generate 4 vertices 3 0) := by
  decide +kernel

private def rows3_5_0 : List Row := [2101312, 131392, 1056896, 66176, 2113552, 528400, 33040, 8272, 1081376, 270368, 16928, 4256, 2162692, 540676, 135172, 8452, 532, 1179656, 294920, 73736, 4616, 296, 2359297, 589825]
private def rows3_5_1 : List Row := [147457, 36865, 577, 145, 37, 1572866, 393218, 98306, 24578, 386, 98, 26]
private def pool3_5 : Masked.Pool := ⟨5, rows3_5_0 ++ rows3_5_1,
  ([(4194303, 68182605824, 532676608), (34087112703, 34363801600, 268562432), (16775049231, 17450405632, 34494021872), (42748344176, 8724154380, 17246978179), (60059188149, 68224008, 8592064578), (68719476735, 0, 0), (64389330266, 4295524996, 34621473), (62226422447, 2181300544, 4311753744), (65472409589, 1090666498, 2156400648), (67096010207, 545267744, 1078198784), (68178276074, 4198417, 537002244)]).toArray, 68719476735⟩
private theorem pool3_5_eq :
    pool3_5 = Masked.prepare 5 (generate 5 vertices 3 0) := by
  decide +kernel

private def rows3_6_0 : List Row := [2098432, 1051136, 525376, 131392, 264320, 66176, 2113552, 132112, 33040, 1081376, 67616, 16928, 2162692, 540676, 33796, 2116, 532, 1179656, 294920, 18440, 1160, 296, 2359297, 589825]
private def rows3_6_1 : List Row := [147457, 2305, 577, 145, 37, 1572866, 393218, 98306, 1538, 386, 98, 26]
private def pool3_6 : Masked.Pool := ⟨6, rows3_6_0 ++ rows3_6_1,
  ([(4194303, 68182605824, 532676608), (34087112703, 34363801600, 268562432), (16775049279, 17450405376, 34494022080), (42747264963, 8725200944, 17247010828), (55731746516, 4362143778, 8625586441), (64389331816, 34112530, 4296032389), (68719476735, 0, 0), (66554401983, 2147762944, 17311808), (65472949079, 1090650248, 2155877408), (67096010731, 545267716, 1078198288), (68178275772, 4198465, 537002498)]).toArray, 68719476735⟩
private theorem pool3_6_eq :
    pool3_6 = Masked.prepare 6 (generate 6 vertices 3 0) := by
  decide +kernel

private def rows3_7_0 : List Row := [2098432, 1051136, 2101312, 525376, 131392, 1056896, 264320, 66176, 528400, 132112, 8272, 270368, 67616, 4256, 2162692, 135172, 8452, 2116, 532, 1179656, 73736, 4616, 1160, 296]
private def rows3_7_1 : List Row := [2359297, 589825, 9217, 2305, 577, 145, 37, 1572866, 393218, 6146, 1538, 386, 98, 26]
private def pool3_7 : Masked.Pool := ⟨7, rows3_7_0 ++ rows3_7_1,
  ([(16777215, 272730423296, 2130706432), (136348450815, 137455206400, 1074249728), (67100197119, 69801621504, 137976088320), (170989050627, 34900812000, 68988044316), (222924832620, 17450664066, 34502410257), (248902446516, 8724287554, 17251172873), (266217607899, 68226080, 8592072964), (274877906943, 0, 0), (270547758447, 4295524880, 34623616), (268385121975, 2181038344, 4311746624), (272713105368, 16793605, 2148007970)]).toArray, 274877906943⟩
private theorem pool3_7_eq :
    pool3_7 = Masked.prepare 7 (generate 7 vertices 3 0) := by
  decide +kernel

private def rows3_8_0 : List Row := [2098432, 1051136, 2101312, 525376, 1056896, 264320, 2113552, 528400, 33040, 8272, 1081376, 270368, 16928, 4256, 540676, 33796, 8452, 2116, 532, 294920, 18440, 4616, 1160, 296]
private def rows3_8_1 : List Row := [2359297, 36865, 9217, 2305, 577, 145, 37, 1572866, 24578, 6146, 1538, 386, 98, 26]
private def pool3_8 : Masked.Pool := ⟨8, rows3_8_0 ++ rows3_8_1,
  ([(16777215, 272730423296, 2130706432), (136348450815, 137455206400, 1074249728), (67100196927, 69801622528, 137976087488), (170989051331, 34900811824, 68988043788), (222924828412, 17450668034, 34502410497), (248901369812, 8725332002, 17251205129), (261890168171, 4362144272, 8625594500), (270547757759, 34112768, 4296036416), (274877906943, 0, 0), (272713103191, 2147500168, 17303584), (272713644968, 16777285, 2147484690)]).toArray, 274877906943⟩
private theorem pool3_8_eq :
    pool3_8 = Masked.prepare 8 (generate 8 vertices 3 0) := by
  decide +kernel

private def rows3_9_0 : List Row := [2098432, 1051136, 2101312, 131392, 1056896, 66176, 2113552, 132112, 33040, 8272, 1081376, 67616, 16928, 4256, 2162692, 135172, 33796, 8452, 2116, 532, 1179656, 73736, 18440, 4616]
private def rows3_9_1 : List Row := [1160, 296, 147457, 36865, 9217, 2305, 577, 145, 37, 98306, 24578, 6146, 1538, 386, 98, 26]
private def pool3_9 : Masked.Pool := ⟨9, rows3_9_0 ++ rows3_9_1,
  ([(67108863, 1090921693184, 8522825728), (545393754111, 549821874176, 4295999488), (268401360959, 279206444032, 551903822784), (683956493763, 139603222576, 275951911436), (891699982036, 69802135586, 138009510153), (995605804924, 34901067778, 69004755073), (1047558708715, 17450533392, 34502385668), (1073536232127, 8724219136, 17251176512), (1090851387223, 68190344, 8592050208), (1099511627775, 0, 0), (1099510561704, 16453, 1049618)]).toArray, 1099511627775⟩
private theorem pool3_9_eq :
    pool3_9 = Masked.prepare 9 (generate 9 vertices 3 0) := by
  decide +kernel

private def rows3_10_0 : List Row := [525376, 131392, 264320, 66176, 528400, 132112, 33040, 8272, 270368, 67616, 16928, 4256, 540676, 135172, 33796, 8452, 2116, 532, 294920, 73736, 18440, 4616, 1160, 296]
private def rows3_10_1 : List Row := [589825, 147457, 36865, 9217, 2305, 577, 145, 37, 393218, 98306, 24578, 6146, 1538, 386, 98, 26]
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

private def rows4_1_0 : List Row := [1720320, 2457600, 1609728, 430080, 2383872, 614400, 1213440, 1582080, 402432, 107520, 2181120, 2365440, 595968, 153600, 1188096, 303360, 1575168, 395520, 100608, 26880, 2167296, 545280, 2360832, 591360]
private def rows4_1_1 : List Row := [148992, 38400, 1089600, 1181760, 297024, 75840, 1573440, 393792, 98880, 25152, 6720, 2117760, 2163840, 541824, 136320, 2359680, 590208, 147840, 37248, 9600, 1083408, 272400, 1180176, 295440]
private def rows4_1_2 : List Row := [74256, 18960, 1573008, 393360, 98448, 24720, 6288, 1680, 2114592, 529440, 2162976, 540960, 135456, 34080, 2359392, 589920, 147552, 36960, 9312, 2400, 1057281, 264705, 2098241, 524609]
private def rows4_1_3 : List Row := [1081473, 270465, 67713, 17025, 2101265, 525329, 131345, 32849, 1179681, 294945, 73761, 18465, 4641, 1185, 2101506, 525570, 2113602, 528450, 132162, 33090, 1050754, 262786, 2162706, 540690]
private def rows4_1_4 : List Row := [135186, 33810, 8466, 2130, 1056802, 264226, 66082, 16546]
private def pool4_1 : Masked.Pool := ⟨1, rows4_1_0 ++ rows4_1_1 ++ rows4_1_2 ++ rows4_1_3 ++ rows4_1_4,
  ([(295147905179352825855, 20282332232399215087680070090752, 77370957307431087828369408), (20282409603651670423947251286015, 0, 0), (19729744638826586458361430015, 19014835166045152591673869467648, 1247844692967691245815020388352), (9487842581335959022803347308543, 10156098838759055635702641328128, 638468183556655765441262649344), (14882263352309413588745679028223, 5080525302704727145109554987008, 319620948637529690092017270784), (16948433806318427658666019700799, 3174087951761626266444856507392, 159887845571616498836375077824), (18617897585653879565739895489603, 1584568095802242390264950342576, 79943922195548467942405453836), (9940336294171069130500765604224, 160935232183218952668113568334, 10181138077297382340778372113457), (15111527693777499728528104065172, 80467613730426226377985515849, 5090414296143744469041161704994), (17696814507721105159258799629888, 40387947268541299847229149349, 2545207148662023964841222506778), (18989612055688694197803182633768, 20193973634270087007483989010, 1272603574328706139136584663237)]).toArray, 20282409603651670423947251286015⟩
private theorem pool4_1_eq :
    pool4_1 = Masked.prepare 1 (generate 1 vertices 4 0) := by
  decide +kernel

private def rows4_3_0 : List Row := [1720320, 2457600, 1609728, 430080, 2383872, 614400, 1213440, 1582080, 402432, 107520, 2181120, 2365440, 595968, 153600, 1188096, 303360, 1575168, 395520, 100608, 26880, 2167296, 545280, 2360832, 591360]
private def rows4_3_1 : List Row := [148992, 38400, 1083408, 272400, 1180176, 295440, 74256, 18960, 2114592, 529440, 2162976, 540960, 135456, 34080, 1058820, 1081860, 270852, 68100, 2098196, 524564, 1572900, 393252, 98340, 24612]
private def rows4_3_2 : List Row := [6180, 1572, 2102280, 2113800, 528648, 132360, 2359320, 589848, 147480, 36888, 9240, 2328, 1050664, 262696, 1057281, 264705, 2101265, 525329, 131345, 1179681, 294945, 73761, 18465, 4641]
private def rows4_3_3 : List Row := [2113541, 528389, 132101, 33029, 2069, 1572873, 393225, 98313, 24585, 6153, 1545, 2101506, 525570, 2162706, 540690, 135186, 33810, 8466, 1056802, 264226, 66082, 2359302, 589830, 147462]
private def rows4_3_4 : List Row := [36870, 9222, 2310, 1081354, 270346, 67594, 16906, 1066]
private def pool4_3 : Masked.Pool := ⟨3, rows4_3_0 ++ rows4_3_1 ++ rows4_3_2 ++ rows4_3_3 ++ rows4_3_4,
  ([(4611686018427387903, 20282399932245113506913853636608, 9671401945231014970261504), (9893853625480922291891077119, 19648593823832995748522171039744, 623921926193193753133189169152), (10131339886871401579801175130111, 10149870386679085277270012592128, 1199330101183566876063563776), (20282409603651670423947251286015, 0, 0), (14889289932351326265773878427647, 5075558999150662294904763318272, 317560672149681863268609540096), (7127722569151300020482161557567, 2854692225193134528052457323520, 10299994809307235875412632404928), (18775049552713084659448156718147, 1427965044836701630591685673904, 79395006101884133907408893964), (14458750945224978999401717651840, 713363590175334145106374853198, 5110295068251357279439158780977), (17682541166625628922867735955604, 39769145104405705398193119561, 2560099291921635795681322210850), (18982475385200907425860168738368, 19903915291529719275604480165, 1280030303159233278811478067482), (19637394330141302061738195071784, 9951882087902250827292609554, 635063391422466111381763604677)]).toArray, 20282409603651670423947251286015⟩
private theorem pool4_3_eq :
    pool4_3 = Masked.prepare 3 (generate 3 vertices 4 0) := by
  decide +kernel

private def rows4_5_0 : List Row := [1720320, 2457600, 1609728, 430080, 2383872, 614400, 1188096, 303360, 2167296, 545280, 1089600, 1573440, 393792, 98880, 25152, 2117760, 2359680, 590208, 147840, 37248, 1180176, 295440, 74256, 1573008]
private def rows4_5_1 : List Row := [393360, 98448, 24720, 2162976, 540960, 135456, 2359392, 589920, 147552, 36960, 1081860, 270852, 2097476, 1179780, 295044, 73860, 4740, 524564, 131156, 1572900, 393252, 98340, 24612, 420]
private def rows4_5_2 : List Row := [2113800, 528648, 2162760, 540744, 135240, 8520, 1049224, 2359320, 589848, 147480, 36888, 600, 262696, 65704, 1057281, 524609, 1081473, 270465, 17025, 2101265, 131345, 32849, 1179681, 294945]
private def rows4_5_3 : List Row := [73761, 4641, 2113541, 528389, 33029, 8261, 1572873, 393225, 98313, 24585, 393, 105, 2101506, 2113602, 528450, 33090, 262786, 2162706, 540690, 135186, 8466, 1056802, 66082, 16546]
private def rows4_5_4 : List Row := [2359302, 589830, 147462, 36870, 582, 150, 1081354, 270346, 16906, 4234]
private def pool4_5 : Masked.Pool := ⟨5, rows4_5_0 ++ rows4_5_1 ++ rows4_5_2 ++ rows4_5_3 ++ rows4_5_4,
  ([(4611686018427387903, 81129619071793567861722209845248, 19342808502148048367910912), (79208838586004749004081987583, 76059055054280034424755144622080, 4991374521740642522029778534400), (78515718331502576412902661554175, 69334331318871560398668038144, 2544585751785233722487675551744), (36721658382010978880372790526975, 43140048809861482831992994103296, 1267931222734219983423220513792), (59554330918522825931040565003327, 21570176739043166280770099641088, 5130757040689483978340499648), (81129638414606681695789005144063, 0, 0), (29772358609645046945394787301379, 10156062656028507191547088880880, 41201217148933127558847128961804), (54784839286174429466852836186432, 5704583730985840381541470446734, 20640215397446411847394698510897), (80631365729204953001272105619092, 319389136074426085055550197833, 178883549327302609461349327138), (70749123382054630882330315384128, 159771976339954413721824135717, 10220743056212096399736865624218), (75969227009934032219545459913384, 79905180010325850241466728722, 5080506224662323626002078501957)]).toArray, 81129638414606681695789005144063⟩
private theorem pool4_5_eq :
    pool4_5 = Masked.prepare 5 (generate 5 vertices 4 0) := by
  decide +kernel

private def rows4_7_0 : List Row := [1582080, 402432, 2365440, 595968, 1188096, 1575168, 395520, 2167296, 2360832, 591360, 1181760, 75840, 1573440, 393792, 6720, 2163840, 136320, 2359680, 590208, 9600, 272400, 1180176, 74256, 1573008]
private def rows4_7_1 : List Row := [393360, 6288, 1680, 529440, 2162976, 135456, 2359392, 589920, 9312, 2400, 1058820, 270852, 68100, 2097476, 1179780, 73860, 4740, 2098196, 524564, 131156, 1572900, 393252, 6180, 1572]
private def rows4_7_2 : List Row := [420, 2102280, 528648, 132360, 2162760, 135240, 8520, 1049224, 2359320, 589848, 9240, 2328, 600, 1050664, 262696, 65704, 1057281, 264705, 2098241, 524609, 270465, 67713, 2101265, 525329]
private def rows4_7_3 : List Row := [131345, 1179681, 73761, 4641, 1185, 528389, 132101, 8261, 2069, 1572873, 393225, 6153, 1545, 393, 105, 2101506, 525570, 528450, 132162, 1050754, 262786, 2162706, 135186, 8466]
private def rows4_7_4 : List Row := [2130, 1056802, 264226, 66082, 2359302, 589830, 9222, 2310, 582, 150, 270346, 67594, 4234, 1066]
private def pool4_7 : Masked.Pool := ⟨7, rows4_7_0 ++ rows4_7_1 ++ rows4_7_2 ++ rows4_7_3 ++ rows4_7_4,
  ([(18446744073709551615, 1298074059891201996460089719914496, 154742486463928460652838912), (1267496008820599436734457970687, 1216944728543771943061234846269440, 79861990081114364634654778064896), (607214462299504380329864656322559, 650146379104992745561417502949376, 40713373229209781241341923033088), (912619802713499559066034005607423, 365090839268044574706519013031936, 20363572652162773360071063665664), (1266971686788036328138486802648079, 20921206044576113353300490875776, 10181321801094465640836788781168), (471165828563202196109083967631504, 172799109204651539256462636239980, 654109276865853171767077478433539), (887136758515173705503157004973920, 86398311845471536779186165778451, 324539144273061664850280911552652), (1298074214633706907132624082305023, 0, 0), (1132614857631349857883111200280869, 21050132769695578711180518482, 165438306869587353670801701505672), (1212818824145655601556797260418192, 2536232226962191976391581635113, 82719158261089113599435240251718), (1296635571136980768028401428425290, 1277708864301878839723931369860, 160934632424260264498722509873)]).toArray, 1298074214633706907132624082305023⟩
private theorem pool4_7_eq :
    pool4_7 = Masked.prepare 7 (generate 7 vertices 4 0) := by
  decide +kernel

private def rows4_9_0 : List Row := [1213440, 107520, 2181120, 153600, 1188096, 100608, 26880, 2167296, 148992, 38400, 1089600, 1181760, 75840, 98880, 25152, 6720, 2117760, 2163840, 136320, 147840, 37248, 9600, 1083408, 1180176]
private def rows4_9_1 : List Row := [74256, 18960, 98448, 24720, 6288, 1680, 2114592, 2162976, 135456, 34080, 147552, 36960, 9312, 2400, 1058820, 1081860, 68100, 2097476, 1179780, 73860, 18564, 4740, 2098196, 131156]
private def rows4_9_2 : List Row := [98340, 24612, 6180, 1572, 420, 2102280, 2113800, 132360, 2162760, 135240, 33864, 8520, 1049224, 147480, 36888, 9240, 2328, 600, 1050664, 65704, 1057281, 2098241, 1081473, 67713]
private def rows4_9_3 : List Row := [17025, 2101265, 131345, 32849, 1179681, 73761, 18465, 4641, 1185, 2113541, 132101, 33029, 8261, 2069, 98313, 24585, 6153, 1545, 393, 105, 2101506, 2113602, 132162, 33090]
private def rows4_9_4 : List Row := [1050754, 2162706, 135186, 33810, 8466, 2130, 1056802, 66082, 16546, 147462, 36870, 9222, 2310, 582, 150, 1081354, 67594, 16906, 4234, 1066]
private def pool4_9 : Masked.Pool := ⟨9, rows4_9_0 ++ rows4_9_1 ++ rows4_9_2 ++ rows4_9_3 ++ rows4_9_4,
  ([(295147905179352825855, 83076744784797084914966841671024640, 4951759861993615920243671040), (40559869864702690651148780568575, 80480606181679028067305505616297984, 2555583685013511298531286870654976), (40199891773788234753247161165545471, 41573871563307605167404654744567808, 1302986399461402135836125357408256), (60337480982439871942260315043922943, 22087624525696561333799741766434816, 651644228420808780427884457163776), (71707145070058945775207567195577359, 11043772648767872661423065435005824, 325832017730423619857308636938352), (35856031044061870388055040589390992, 5519430290031546000477906507176044, 41701288402463825667954994170954499), (62057512785427095221043491970361637, 168597704067093210667549638808658, 20850639247063053624776899658351240), (69953347135543989630620599948056720, 2677951594145015178766019778848291, 10445451006868237247101321540616524), (77833251595542540993208469052048960, 40901543828142058530727994853657, 5202596597186559004748744220618918), (83076749736557242056487941267521535, 0, 0), (80475278162615905796728674506830698, 173314033386720395605013889156, 2601298259907949539363661746801681)]).toArray, 83076749736557242056487941267521535⟩
private theorem pool4_9_eq :
    pool4_9 = Masked.prepare 9 (generate 9 vertices 4 0) := by
  decide +kernel

private def pools4 (v : Vertex) : Masked.Pool :=
  match v.val with
  | 1 => pool4_1
  | 3 => pool4_3
  | 5 => pool4_5
  | 7 => pool4_7
  | 9 => pool4_9
  | _ => Masked.prepare v (generate v vertices 4 0)

private theorem pools4_eq (v : Vertex) :
    pools4 v = Masked.prepare v (generate v vertices 4 0) := by
  fin_cases v
  · rfl
  · exact pool4_1_eq
  · rfl
  · exact pool4_3_eq
  · rfl
  · exact pool4_5_eq
  · rfl
  · exact pool4_7_eq
  · rfl
  · exact pool4_9_eq
  · rfl

private def fastPools (high : Vertex) : List Masked.Pool :=
  (order high).map fun v => if v = high then pools4 v else pools3 v

private theorem fastPools_eq (high : Vertex) : fastPools high =
    (order high).map (fun v => Masked.prepare v (domain high v)) := by
  unfold fastPools
  apply List.map_congr_left
  intro v _
  by_cases hv : v = high
  · simp [domain, hv, pools4_eq]
  · simp [domain, hv, pools3_eq]

private theorem case1 :
    (Masked.search 11 (fastPools 1)).all disconnected = true := by
  decide +kernel

private theorem case3 :
    (Masked.search 11 (fastPools 3)).all disconnected = true := by
  decide +kernel

private theorem case5 :
    (Masked.search 11 (fastPools 5)).all disconnected = true := by
  decide +kernel

private theorem case7 :
    (Masked.search 11 (fastPools 7)).all disconnected = true := by
  decide +kernel

private theorem case9 :
    (Masked.search 11 (fastPools 9)).all disconnected = true := by
  decide +kernel

private theorem masked_certificate (high : Vertex) (heven : high ∉ oddLabels) :
    (Masked.enumerate high).all disconnected = true := by
  change (Masked.search 11 ((order high).map (fun v => Masked.prepare v (domain high v)))).all _ = true
  rw [← fastPools_eq]
  fin_cases high
  · exact (heven (by decide)).elim
  · exact case1
  · exact (heven (by decide)).elim
  · exact case3
  · exact (heven (by decide)).elim
  · exact case5
  · exact (heven (by decide)).elim
  · exact case7
  · exact (heven (by decide)).elim
  · exact case9
  · exact (heven (by decide)).elim

private theorem enumeration_certificate (high : Vertex) (heven : high ∉ oddLabels) :
    (enumerate high).all disconnected = true := by
  rw [← Masked.enumerate_eq high]
  exact masked_certificate high heven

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
