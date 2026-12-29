module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Erdos590Larson.InteractionScheme
public import Erdos590Larson.LarsonLemmas

@[expose] public section

/-!
# Larson's Lemma 3.8

Given an infinite set `N ⊆ ℕ`, we construct an `ℕ`-indexed family of sets `X_j` (`j ≥ 1`) of
strictly increasing lists of natural numbers such that:
1. Every list in `X_j` has fixed length `d_j(j)`, strictly increasing in `j`.
2. `X_j` is parameterized in a length-lexicographic order-preserving way by strictly increasing
   `j`-tuples of natural numbers `ks` (giving order type `ω ^ j`).
3. For any `1 ≤ j < r`, `x ∈ X_j`, and `y ∈ X_r`, there exists `l` with `1 ≤ l ≤ 2 * j + 1`
   such that `FormPair l x y` and every element `z ∈ interScheme l x y` satisfies
   `Nat.nth (· ∈ N) l < z ∧ z ∈ N`.

Reference: J. A. Larson, *A short proof of a partition theorem for the ordinal `ω^ω`*,
Annals of Mathematical Logic 6 (1973/74), 129–145, Lemma 3.8.
-/

namespace Erdos590Larson

open Set

/-! ### Global telescoping cursor for Lemma 3.8 -/

/-- Stage starting cursor `stageStart N k` in the enumeration `Nat.nth (· ∈ N)` of an infinite
set `N ⊆ ℕ`. At stage `k`, we allocate:
1. `d^k` of length `k + 1` at `stageStart N k`;
2. `a_k` of length `d^k_0` at `stageStart N k + (k + 1)`;
3. for `1 ≤ j < k` and `1 ≤ i ≤ j`, `b(i, j, k)` of length `d^j_i - d^j_{i-1}`, whose total
   length across `1 ≤ i ≤ j` telescopes to `d^j_j - d^j_0`. -/
noncomputable def stageStart (N : Set ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k ih =>
    match k with
    | 0 => 4
    | k' + 1 =>
      let s_prev := ih k' (Nat.lt_succ_self k')
      let d0_prev := Nat.nth (· ∈ N) s_prev
      let bTotal : ℕ :=
        ∑ j ∈ Finset.range k',
          if hj : 1 ≤ j ∧ j < k' then
            let sj := ih j (Nat.lt_trans hj.2 (Nat.lt_succ_self k'))
            Nat.nth (· ∈ N) (sj + j) - Nat.nth (· ∈ N) sj
          else 0
      max (2 * (k' + 1) + 2) (s_prev + (k' + 1) + d0_prev + bTotal)

/-- The `r`-th entry `d^j_r = Nat.nth (· ∈ N) (stageStart N j + r)` of the length-marker block
at stage `j`. -/
noncomputable def dVal38 (N : Set ℕ) (j r : ℕ) : ℕ :=
  Nat.nth (· ∈ N) (stageStart N j + r)

/-- Total length of all `b(i, j, k)` blocks with `1 ≤ j < bound`. -/
noncomputable def stageBTotal (N : Set ℕ) (bound : ℕ) : ℕ :=
  ∑ j ∈ Finset.range bound, if 1 ≤ j then dVal38 N j j - dVal38 N j 0 else 0

lemma stageStart_zero (N : Set ℕ) : stageStart N 0 = 4 := by
  rw [stageStart, WellFounded.fix_eq]

lemma stageStart_succ (N : Set ℕ) (k : ℕ) :
    stageStart N (k + 1) =
      max (2 * (k + 1) + 2) (stageStart N k + (k + 1) + dVal38 N k 0 + stageBTotal N k) := by
  have h0 : dVal38 N k 0 = Nat.nth (· ∈ N) (stageStart N k) := by simp [dVal38]
  rw [h0]
  conv_lhs => rw [stageStart, WellFounded.fix_eq]
  dsimp only
  congr 1
  congr 1
  unfold stageBTotal
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  by_cases hj1 : 1 ≤ j
  · simp only [hj1, hjk, and_self, ↓reduceDIte, ↓reduceIte, dVal38, Nat.add_zero, stageStart]
  · simp only [hj1, false_and, ↓reduceDIte, ↓reduceIte]

lemma stageStart_ge (N : Set ℕ) (k : ℕ) : 2 * k + 2 ≤ stageStart N k := by
  cases k with
  | zero => rw [stageStart_zero]; omega
  | succ k' => rw [stageStart_succ]; exact le_max_left _ _

lemma stageStart_step_le (N : Set ℕ) (k : ℕ) :
    stageStart N k + (k + 1) + dVal38 N k 0 + stageBTotal N k ≤ stageStart N (k + 1) := by
  rw [stageStart_succ]; exact le_max_right _ _

lemma stageStart_mono (N : Set ℕ) : Monotone (stageStart N) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have := stageStart_step_le N k
  omega

lemma stageBTotal_succ (N : Set ℕ) (j : ℕ) (hj : 1 ≤ j) :
    stageBTotal N (j + 1) = stageBTotal N j + (dVal38 N j j - dVal38 N j 0) := by
  simp only [stageBTotal, Finset.sum_range_succ, hj, ↓reduceIte]

lemma stageBTotal_mono (N : Set ℕ) : Monotone (stageBTotal N) := by
  refine monotone_nat_of_le_succ fun j => ?_
  simp only [stageBTotal, Finset.sum_range_succ]
  omega

lemma dVal38_strictMono_r {N : Set ℕ} (hN : N.Infinite) (j : ℕ) :
    StrictMono (dVal38 N j) := by
  intro r₁ r₂ hr
  exact Nat.nth_strictMono hN (by omega : stageStart N j + r₁ < stageStart N j + r₂)

lemma dVal38_pos {N : Set ℕ} (hN : N.Infinite) (j r : ℕ) : 0 < dVal38 N j r := by
  have h1 : stageStart N j + r ≤ dVal38 N j r := (Nat.nth_strictMono hN).id_le _
  have h2 := stageStart_ge N j
  omega

lemma dVal38_diag_strictMono {N : Set ℕ} (hN : N.Infinite) :
    StrictMono (fun j => dVal38 N j j) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  apply Nat.nth_strictMono hN
  have := stageStart_step_le N j
  omega

/-- Block `a_j` of length `dVal38 N j 0` allocated at stage `j`. -/
noncomputable def aBlk38 (N : Set ℕ) (j : ℕ) : List ℕ :=
  nthBlock N (stageStart N j + (j + 1)) (dVal38 N j 0)

/-- Starting offset of `b(i, j, k)` (for `1 ≤ j < k`, `1 ≤ i ≤ j`) inside stage `k`. -/
noncomputable def bStart38 (N : Set ℕ) (k j i : ℕ) : ℕ :=
  stageStart N k + (k + 1) + dVal38 N k 0 + stageBTotal N j + (dVal38 N j (i - 1) - dVal38 N j 0)

/-- Length of `b(i, j, k)` (`1 ≤ i ≤ j`). -/
noncomputable def bLen38 (N : Set ℕ) (j i : ℕ) : ℕ :=
  dVal38 N j i - dVal38 N j (i - 1)

/-- Block `b(i, j, k)` allocated at stage `k` (for `1 ≤ j < k`, `1 ≤ i ≤ j`). -/
noncomputable def bBlk38 (N : Set ℕ) (i j k : ℕ) : List ℕ :=
  nthBlock N (bStart38 N k j i) (bLen38 N j i)

lemma bLen38_pos {N : Set ℕ} (hN : N.Infinite) {j i : ℕ} (hi : 1 ≤ i) :
    0 < bLen38 N j i := by
  have hlt : dVal38 N j (i - 1) < dVal38 N j i := dVal38_strictMono_r hN j (by omega)
  simp only [bLen38]; omega

lemma aBlk38_ne_nil {N : Set ℕ} (hN : N.Infinite) (j : ℕ) : aBlk38 N j ≠ [] :=
  nthBlock_ne_nil N _ (dVal38_pos hN j 0)

lemma bBlk38_ne_nil {N : Set ℕ} (hN : N.Infinite) {i j k : ℕ} (hi : 1 ≤ i) :
    bBlk38 N i j k ≠ [] :=
  nthBlock_ne_nil N _ (bLen38_pos hN hi)

lemma bStart38_add_bLen38 {N : Set ℕ} (hN : N.Infinite) {k j i : ℕ} (hi : 1 ≤ i) :
    bStart38 N k j i + bLen38 N j i =
      stageStart N k + (k + 1) + dVal38 N k 0 + stageBTotal N j + (dVal38 N j i - dVal38 N j 0) := by
  have h0 : dVal38 N j 0 ≤ dVal38 N j (i - 1) := (dVal38_strictMono_r hN j).monotone (Nat.zero_le _)
  have h1 : dVal38 N j (i - 1) ≤ dVal38 N j i := (dVal38_strictMono_r hN j).monotone (by omega)
  simp only [bStart38, bLen38]; omega

lemma bStart38_end_le_stageStart_succ {N : Set ℕ} (hN : N.Infinite) {k j i : ℕ}
    (hj1 : 1 ≤ j) (hjk : j < k) (hi1 : 1 ≤ i) (hij : i ≤ j) :
    bStart38 N k j i + bLen38 N j i ≤ stageStart N (k + 1) := by
  rw [bStart38_add_bLen38 hN hi1]
  have hdi : dVal38 N j i ≤ dVal38 N j j := (dVal38_strictMono_r hN j).monotone hij
  have htot1 : stageBTotal N j + (dVal38 N j j - dVal38 N j 0) = stageBTotal N (j + 1) :=
    (stageBTotal_succ N j hj1).symm
  have htot2 : stageBTotal N (j + 1) ≤ stageBTotal N k := stageBTotal_mono N (by omega)
  have hstep := stageStart_step_le N k
  omega

/-- Any block `a_j` ends before stage `j + 1`. -/
lemma aBlk38_end_le_stageStart_succ (N : Set ℕ) (j : ℕ) :
    stageStart N j + (j + 1) + dVal38 N j 0 ≤ stageStart N (j + 1) := by
  have := stageStart_step_le N j
  omega

/-- Ordering between `a_j` and any `a_r` with `j < r`. -/
lemma aBlk38_lt_aBlk38 {N : Set ℕ} (hN : N.Infinite) {j r : ℕ} (hjr : j < r) :
    ListLT (aBlk38 N j) (aBlk38 N r) := by
  apply nthBlock_listLT hN
  have h1 := aBlk38_end_le_stageStart_succ N j
  have h2 := stageStart_mono N (by omega : j + 1 ≤ r)
  omega

/-- Ordering between `a_j` and `b(i, j', k)` when `j ≤ k`. -/
lemma aBlk38_lt_bBlk38 {N : Set ℕ} (hN : N.Infinite) {j i j' k : ℕ} (hjk : j ≤ k) :
    ListLT (aBlk38 N j) (bBlk38 N i j' k) := by
  apply nthBlock_listLT hN
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · simp only [bStart38]; omega
  · have h1 := aBlk38_end_le_stageStart_succ N j
    have h2 := stageStart_mono N (by omega : j + 1 ≤ k)
    simp only [bStart38]; omega

/-- Ordering between `b(i, j, k)` and `a_r` when `k < r`. -/
lemma bBlk38_lt_aBlk38 {N : Set ℕ} (hN : N.Infinite) {i j k r : ℕ}
    (hj1 : 1 ≤ j) (hjk : j < k) (hi1 : 1 ≤ i) (hij : i ≤ j) (hkr : k < r) :
    ListLT (bBlk38 N i j k) (aBlk38 N r) := by
  apply nthBlock_listLT hN
  have h1 := bStart38_end_le_stageStart_succ hN hj1 hjk hi1 hij
  have h2 := stageStart_mono N (by omega : k + 1 ≤ r)
  omega

/-- Ordering between `b(i₁, j₁, k₁)` and `b(i₂, j₂, k₂)` whenever `(k₁, j₁, i₁) <_{lex} (k₂, j₂, i₂)`. -/
lemma bBlk38_lt_bBlk38 {N : Set ℕ} (hN : N.Infinite) {i₁ j₁ k₁ i₂ j₂ k₂ : ℕ}
    (hj₁1 : 1 ≤ j₁) (hj₁k : j₁ < k₁) (hi₁1 : 1 ≤ i₁) (hi₁j : i₁ ≤ j₁)
    (hlex : k₁ < k₂ ∨ (k₁ = k₂ ∧ (j₁ < j₂ ∨ (j₁ = j₂ ∧ i₁ < i₂)))) :
    ListLT (bBlk38 N i₁ j₁ k₁) (bBlk38 N i₂ j₂ k₂) := by
  apply nthBlock_listLT hN
  rcases hlex with hklt | ⟨rfl, hjlt | ⟨rfl, hilt⟩⟩
  · have h1 := bStart38_end_le_stageStart_succ hN hj₁1 hj₁k hi₁1 hi₁j
    have h2 := stageStart_mono N (by omega : k₁ + 1 ≤ k₂)
    have h3 : stageStart N k₂ ≤ bStart38 N k₂ j₂ i₂ := by simp only [bStart38]; omega
    omega
  · rw [bStart38_add_bLen38 hN hi₁1]
    have hdi : dVal38 N j₁ i₁ ≤ dVal38 N j₁ j₁ := (dVal38_strictMono_r hN j₁).monotone hi₁j
    have htot1 : stageBTotal N j₁ + (dVal38 N j₁ j₁ - dVal38 N j₁ 0) = stageBTotal N (j₁ + 1) :=
      (stageBTotal_succ N j₁ hj₁1).symm
    have htot2 : stageBTotal N (j₁ + 1) ≤ stageBTotal N j₂ := stageBTotal_mono N (by omega)
    simp only [bStart38]; omega
  · rw [bStart38_add_bLen38 hN hi₁1]
    have hdi : dVal38 N j₁ i₁ ≤ dVal38 N j₁ (i₂ - 1) :=
      (dVal38_strictMono_r hN j₁).monotone (by omega)
    simp only [bStart38]; omega

/-! ### The Larson blocks `larsonBlocks` and elements `larsonElem` -/

/-- The list of `j + 1` blocks `[a_j, b(1, j, k_1), ..., b(j, j, k_j)]` for a `j`-tuple `ks`. -/
noncomputable def larsonBlocks (N : Set ℕ) (j : ℕ) (ks : List ℕ) : List (List ℕ) :=
  aBlk38 N j :: (List.range ks.length).map fun idx =>
    bBlk38 N (idx + 1) j (ks[idx]?.getD 0)

/-- The flattened list `a_j ++ b(1, j, k_1) ++ ... ++ b(j, j, k_j)`. -/
noncomputable def larsonElem (N : Set ℕ) (j : ℕ) (ks : List ℕ) : List ℕ :=
  (larsonBlocks N j ks).flatten

lemma larsonBlocks_length (N : Set ℕ) (j : ℕ) (ks : List ℕ) :
    (larsonBlocks N j ks).length = ks.length + 1 := by
  simp [larsonBlocks]

lemma larsonBlocks_ne_nil (N : Set ℕ) (j : ℕ) (ks : List ℕ) :
    larsonBlocks N j ks ≠ [] := List.cons_ne_nil _ _

lemma larsonBlocks_all_ne_nil {N : Set ℕ} (hN : N.Infinite) (j : ℕ) (ks : List ℕ) :
    ∀ u ∈ larsonBlocks N j ks, u ≠ [] := by
  intro u hu
  simp only [larsonBlocks, List.mem_cons, List.mem_map, List.mem_range] at hu
  rcases hu with rfl | ⟨idx, _, rfl⟩
  · exact aBlk38_ne_nil hN j
  · exact bBlk38_ne_nil hN (by omega)

/-- For a valid strictly increasing `j`-tuple `ks` with all entries `> j`,
`accLengths 0 (larsonBlocks N j ks) = nthBlock N (stageStart N j) (j + 1)`. -/
lemma accLengths_larsonBlocks {N : Set ℕ} (hN : N.Infinite) {j : ℕ} {ks : List ℕ}
    (hlen : ks.length = j) :
    accLengths 0 (larsonBlocks N j ks) = nthBlock N (stageStart N j) (j + 1) := by
  have hacc_app : ∀ (acc : ℕ) (ls₁ ls₂ : List (List ℕ)),
      accLengths acc (ls₁ ++ ls₂) =
        accLengths acc ls₁ ++ accLengths (acc + ls₁.flatten.length) ls₂ := by
    intro acc ls₁ ls₂
    induction ls₁ generalizing acc with
    | nil => simp [accLengths]
    | cons u us ihu =>
      simp only [List.cons_append, accLengths, List.flatten_cons, List.length_append, ihu,
        Nat.add_assoc]
  -- Prove by induction on `t` that the prefix of `t` b-blocks after `aBlk38 N j`
  -- has `accLengths 0` equal to `nthBlock N (stageStart N j) (t + 1)` and total length `dVal38 N j t`.
  have hgen : ∀ t : ℕ,
      let blks := aBlk38 N j :: (List.range t).map fun idx => bBlk38 N (idx + 1) j (ks[idx]?.getD 0)
      accLengths 0 blks = nthBlock N (stageStart N j) (t + 1) ∧
      blks.flatten.length = dVal38 N j t := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [accLengths, aBlk38, nthBlock, dVal38]
      · simp [aBlk38, nthBlock_length]
    | succ t ih =>
      have hsplit :
          aBlk38 N j :: (List.range (t + 1)).map (fun idx => bBlk38 N (idx + 1) j (ks[idx]?.getD 0)) =
          (aBlk38 N j :: (List.range t).map (fun idx => bBlk38 N (idx + 1) j (ks[idx]?.getD 0))) ++
            [bBlk38 N (t + 1) j (ks[t]?.getD 0)] := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
      have hlt : dVal38 N j t < dVal38 N j (t + 1) := dVal38_strictMono_r hN j (Nat.lt_succ_self t)
      have hsum : dVal38 N j t + bLen38 N j (t + 1) = dVal38 N j (t + 1) := by
        simp only [bLen38, Nat.add_sub_cancel]; omega
      refine ⟨?_, ?_⟩
      · rw [hsplit, hacc_app, ih.1, Nat.zero_add, ih.2]
        simp only [accLengths, bBlk38, nthBlock_length, hsum]
        simp only [nthBlock, List.range_succ, List.map_append, List.map_singleton, dVal38]
      · rw [hsplit, List.flatten_append, List.length_append, ih.2]
        simp only [List.flatten_singleton, bBlk38, nthBlock_length, hsum]
  simpa only [larsonBlocks, hlen] using (hgen j).1

/-- Every `larsonElem N j ks` has length `dVal38 N j j`. -/
lemma larsonElem_length {N : Set ℕ} (hN : N.Infinite) {j : ℕ} {ks : List ℕ}
    (hlen : ks.length = j) :
    (larsonElem N j ks).length = dVal38 N j j := by
  have hlast := accLengths_getLast 0 (aBlk38 N j)
    ((List.range ks.length).map fun idx => bBlk38 N (idx + 1) j (ks[idx]?.getD 0))
  simp only [Nat.zero_add] at hlast
  have hacc := accLengths_larsonBlocks hN hlen
  dsimp only [larsonBlocks] at hacc
  have hget := congrArg List.getLast? hacc
  rw [List.getLast?_eq_some_getLast (by simp [accLengths]),
    List.getLast?_eq_some_getLast (nthBlock_ne_nil N _ (by omega)), Option.some.injEq] at hget
  change (aBlk38 N j :: _).flatten.length = _
  rw [← hlast, hget]
  simp only [nthBlock]
  rw [List.getLast_eq_getElem]
  simp [dVal38]

/-- Every `larsonElem N j ks` (for `1 ≤ j`, `ks.length = j`, `ks.Pairwise (· < ·)`, `∀ k ∈ ks, j < k`)
is strictly increasing (`Pairwise (· < ·)`). -/
lemma larsonElem_pairwise {N : Set ℕ} (hN : N.Infinite) {j : ℕ} {ks : List ℕ}
    (hj : 1 ≤ j) (hlen : ks.length = j) (hpw : ks.Pairwise (· < ·)) (hgt : ∀ k ∈ ks, j < k) :
    (larsonElem N j ks).Pairwise (· < ·) := by
  -- Prove by induction on `t ≤ j` that the first `t` b-blocks after `aBlk38 N j` form a strictly increasing list.
  have hgen : ∀ t, t ≤ j →
      (aBlk38 N j :: (List.range t).map (fun idx => bBlk38 N (idx + 1) j (ks[idx]?.getD 0))).flatten.Pairwise (· < ·) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.flatten_singleton]
      exact nthBlock_pairwise hN _ _
    | succ t ih =>
      have hsplit :
          aBlk38 N j :: (List.range (t + 1)).map (fun idx => bBlk38 N (idx + 1) j (ks[idx]?.getD 0)) =
          (aBlk38 N j :: (List.range t).map (fun idx => bBlk38 N (idx + 1) j (ks[idx]?.getD 0))) ++
            [bBlk38 N (t + 1) j (ks[t]?.getD 0)] := by
        rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
      rw [hsplit, List.flatten_append, pairwise_lt_append]
      refine ⟨ih (by omega), by simp only [List.flatten_singleton]; exact nthBlock_pairwise hN _ _, ?_⟩
      intro u hu v hv
      simp only [List.flatten_singleton] at hv
      have ht_lt : t < ks.length := by omega
      have hkt_eq : ks[t]?.getD 0 = ks[t]'ht_lt := by simp [List.getElem?_eq_getElem ht_lt]
      rw [hkt_eq] at hv
      have hkt_gt : j < ks[t]'ht_lt := hgt _ (List.getElem_mem ht_lt)
      simp only [List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_map,
        List.mem_range] at hu
      rcases hu with hu0 | ⟨_, ⟨idx, hidx, rfl⟩, huidx⟩
      · exact aBlk38_lt_bBlk38 hN (by omega : j ≤ ks[t]'ht_lt) u hu0 v hv
      · have hidx_lt : idx < ks.length := by omega
        have hkidx_eq : ks[idx]?.getD 0 = ks[idx]'hidx_lt := by simp [List.getElem?_eq_getElem hidx_lt]
        rw [hkidx_eq] at huidx
        have hkidx_gt : j < ks[idx]'hidx_lt := hgt _ (List.getElem_mem hidx_lt)
        have hklt : ks[idx]'hidx_lt < ks[t]'ht_lt := List.pairwise_iff_getElem.mp hpw idx t hidx_lt ht_lt hidx
        exact bBlk38_lt_bBlk38 hN hj hkidx_gt (by omega) (by omega) (Or.inl hklt) u huidx v hv
  simpa only [larsonElem, larsonBlocks, hlen] using hgen j le_rfl

/-- Helper: if two lists share a prefix `p` and continue with nonempty blocks `u, v` with
`ListLT u v`, then `p ++ u ++ r₁ <_{lex} p ++ v ++ r₂`. -/
private lemma lex_of_prefix_listLT {p u v r₁ r₂ : List ℕ}
    (hu : u ≠ []) (hv : v ≠ []) (hlt : ListLT u v) :
    List.Lex (· < ·) (p ++ u ++ r₁) (p ++ v ++ r₂) := by
  induction p with
  | nil =>
    cases u with
    | nil => exact absurd rfl hu
    | cons a us =>
      cases v with
      | nil => exact absurd rfl hv
      | cons b vs =>
        simp only [List.nil_append, List.cons_append]
        exact List.Lex.rel (hlt a List.mem_cons_self b List.mem_cons_self)
  | cons x xs ih =>
    simp only [List.cons_append]
    exact List.Lex.cons ih

/-- `larsonElem N j` is strictly order-preserving for `List.Lex (· < ·)` on valid `j`-tuples! -/
lemma larsonElem_strictMono_lex {N : Set ℕ} (hN : N.Infinite) {j : ℕ} (hj : 1 ≤ j)
    {ks₁ ks₂ : List ℕ} (hl₁ : ks₁.length = j) (hl₂ : ks₂.length = j)
    (hgt₁ : ∀ k ∈ ks₁, j < k)
    (hlex : List.Lex (· < ·) ks₁ ks₂) :
    List.Lex (· < ·) (larsonElem N j ks₁) (larsonElem N j ks₂) := by
  -- Find the first index `t < j` where `ks₁[t] < ks₂[t]` and `∀ s < t, ks₁[s] = ks₂[s]`.
  have hex : ∃ t : ℕ, ∃ (ht₁ : t < ks₁.length) (ht₂ : t < ks₂.length),
      ks₁[t]'ht₁ < ks₂[t]'ht₂ ∧ ∀ s (hs₁ : s < ks₁.length) (hs₂ : s < ks₂.length), s < t →
        ks₁[s]'hs₁ = ks₂[s]'hs₂ := by
    clear hj hgt₁
    induction hlex generalizing j with
    | nil => simp at hl₁ hl₂; omega
    | @rel a b l₁ l₂ hab =>
      refine ⟨0, by simp, by simp, hab, fun s _ _ hs => by omega⟩
    | @cons a l₁ l₂ _ ih =>
      have hj' : l₁.length = j - 1 ∧ l₂.length = j - 1 := by simp at hl₁ hl₂; omega
      obtain ⟨t, ht₁, ht₂, hlt, hpre⟩ := ih hj'.1 hj'.2
      refine ⟨t + 1, by simp; omega, by simp; omega, hlt, fun s hs₁ hs₂ hs => ?_⟩
      cases s with
      | zero => rfl
      | succ s' => exact hpre s' (by simp at hs₁; omega) (by simp at hs₂; omega) (by omega)
  obtain ⟨t, ht₁, ht₂, hlt_t, hpre⟩ := hex
  -- Split `List.range j = List.range t ++ [t] ++ (List.range (j - t - 1)).map (· + (t + 1))`.
  have hrange_split : List.range j =
      List.range t ++ (t :: (List.range (j - t - 1)).map (· + (t + 1))) := by
    have h1 : j = t + (j - t) := by omega
    have h2 : j - t = (j - t - 1) + 1 := by omega
    conv_lhs => rw [h1, List.range_add]
    congr 1
    rw [h2, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun x _ => by dsimp only [Function.comp_def]; omega
  let p := aBlk38 N j ++ ((List.range t).map fun idx => bBlk38 N (idx + 1) j (ks₁[idx]?.getD 0)).flatten
  have hp_eq : ((List.range t).map fun idx => bBlk38 N (idx + 1) j (ks₁[idx]?.getD 0)) =
      ((List.range t).map fun idx => bBlk38 N (idx + 1) j (ks₂[idx]?.getD 0)) := by
    refine List.map_congr_left fun s hs => ?_
    rw [List.mem_range] at hs
    have hs₁ : s < ks₁.length := by omega
    have hs₂ : s < ks₂.length := by omega
    simp only [List.getElem?_eq_getElem hs₁, List.getElem?_eq_getElem hs₂, Option.getD_some,
      hpre s hs₁ hs₂ hs]
  have heq₁ : larsonElem N j ks₁ =
      p ++ bBlk38 N (t + 1) j (ks₁[t]'ht₁) ++
        (((List.range (j - t - 1)).map (· + (t + 1))).map
          fun idx => bBlk38 N (idx + 1) j (ks₁[idx]?.getD 0)).flatten := by
    dsimp only [larsonElem, larsonBlocks, p]
    rw [hl₁, hrange_split, List.map_append, List.map_cons, List.flatten_cons, List.flatten_append,
      List.flatten_cons, List.getElem?_eq_getElem ht₁, Option.getD_some]
    simp only [List.append_assoc]
  have heq₂ : larsonElem N j ks₂ =
      p ++ bBlk38 N (t + 1) j (ks₂[t]'ht₂) ++
        (((List.range (j - t - 1)).map (· + (t + 1))).map
          fun idx => bBlk38 N (idx + 1) j (ks₂[idx]?.getD 0)).flatten := by
    dsimp only [larsonElem, larsonBlocks, p]
    rw [hl₂, hrange_split, List.map_append, List.map_cons, List.flatten_cons, List.flatten_append,
      List.flatten_cons, List.getElem?_eq_getElem ht₂, Option.getD_some, ← hp_eq]
    simp only [List.append_assoc]
  rw [heq₁, heq₂]
  have hkt₁_gt : j < ks₁[t]'ht₁ := hgt₁ _ (List.getElem_mem ht₁)
  exact lex_of_prefix_listLT (bBlk38_ne_nil hN (by omega)) (bBlk38_ne_nil hN (by omega))
    (bBlk38_lt_bBlk38 hN hj hkt₁_gt (by omega) (by omega) (Or.inl hlt_t))

private lemma pairwise_lt_accLengths_aux :
    ∀ (acc : ℕ) (ls : List (List ℕ)), (∀ u ∈ ls, u ≠ []) →
      (accLengths acc ls).Pairwise (· < ·)
  | _, [], _ => List.Pairwise.nil
  | acc, u :: us, hne => by
    have hu : 0 < u.length := List.length_pos_of_ne_nil (hne u List.mem_cons_self)
    refine List.Pairwise.cons ?_ (pairwise_lt_accLengths_aux (acc + u.length) us
      (fun v hv => hne v (List.mem_cons_of_mem _ hv)))
    intro y hy
    have hgt : ∀ (a : ℕ) (ls : List (List ℕ)), (∀ v ∈ ls, v ≠ []) →
        ∀ z ∈ accLengths a ls, a < z := by
      intro a ls
      induction ls generalizing a with
      | nil => intro _ _ hz; simp [accLengths] at hz
      | cons v vs ihv =>
        intro hnev z hz
        have hv : 0 < v.length := List.length_pos_of_ne_nil (hnev v List.mem_cons_self)
        simp only [accLengths, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · omega
        · have := ihv (a + v.length) (fun w hw => hnev w (List.mem_cons_of_mem _ hw)) z hz'
          omega
    exact hgt (acc + u.length) us (fun v hv => hne v (List.mem_cons_of_mem _ hv)) y hy

/-! ### Larson's Lemma 3.8 (Main Cross-Level Theorem) -/

/-- **Larson's Lemma 3.8**:
For any infinite `N ⊆ ℕ`, `1 ≤ j < r`, and valid strictly increasing tuples `ks` (of length `j`,
entries `> j`) and `ps` (of length `r`, entries `> r`), there exists `l` with `1 ≤ l ≤ 2 * j + 1`
such that `FormPair l (larsonElem N j ks) (larsonElem N r ps)` and every element
`z ∈ interScheme l (larsonElem N j ks) (larsonElem N r ps)` satisfies
`Nat.nth (· ∈ N) l < z ∧ z ∈ N`. -/
theorem larson_lemma_3_8 {N : Set ℕ} (hN : N.Infinite) {j r : ℕ} (hj : 1 ≤ j) (hjr : j < r)
    {ks ps : List ℕ}
    (hlk : ks.length = j) (hpk : ks.Pairwise (· < ·)) (hgtk : ∀ k ∈ ks, j < k)
    (hlp : ps.length = r) (hpp : ps.Pairwise (· < ·)) (hgtp : ∀ p ∈ ps, r < p) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 2 * j + 1 ∧
      FormPair l (larsonElem N j ks) (larsonElem N r ps) ∧
      ∀ z ∈ interScheme l (larsonElem N j ks) (larsonElem N r ps),
        Nat.nth (· ∈ N) l < z ∧ z ∈ N := by
  let as := larsonBlocks N j ks
  let bs := larsonBlocks N r ps
  have hpwa : as.flatten.Pairwise (· < ·) := larsonElem_pairwise hN hj hlk hpk hgtk
  have hpwb : bs.flatten.Pairwise (· < ·) := larsonElem_pairwise hN (by omega) hlp hpp hgtp
  have hnea : ∀ u ∈ as, u ≠ [] := larsonBlocks_all_ne_nil hN j ks
  have hneb : ∀ v ∈ bs, v ≠ [] := larsonBlocks_all_ne_nil hN r ps
  -- Every block in `as` is comparable to every block in `bs` (distinct global cursor slots).
  have hcomp : ∀ u ∈ as, ∀ v ∈ bs, ListLT u v ∨ ListLT v u := by
    intro u hu v hv
    simp only [as, larsonBlocks, List.mem_cons, List.mem_map, List.mem_range] at hu
    simp only [bs, larsonBlocks, List.mem_cons, List.mem_map, List.mem_range] at hv
    rcases hu with rfl | ⟨idx₁, hidx₁, rfl⟩
    · rcases hv with rfl | ⟨idx₂, hidx₂, rfl⟩
      · exact Or.inl (aBlk38_lt_aBlk38 hN hjr)
      · have hp_eq : ps[idx₂]?.getD 0 = ps[idx₂]'hidx₂ := by simp [List.getElem?_eq_getElem hidx₂]
        rw [hp_eq]
        have hp_gt : r < ps[idx₂]'hidx₂ := hgtp _ (List.getElem_mem hidx₂)
        exact Or.inl (aBlk38_lt_bBlk38 hN (by omega))
    · have hk_eq : ks[idx₁]?.getD 0 = ks[idx₁]'hidx₁ := by simp [List.getElem?_eq_getElem hidx₁]
      rw [hk_eq]
      have hk_gt : j < ks[idx₁]'hidx₁ := hgtk _ (List.getElem_mem hidx₁)
      rcases hv with rfl | ⟨idx₂, hidx₂, rfl⟩
      · by_cases hkr : ks[idx₁]'hidx₁ < r
        · exact Or.inl (bBlk38_lt_aBlk38 hN hj hk_gt (by omega) (by omega) hkr)
        · exact Or.inr (aBlk38_lt_bBlk38 hN (by omega))
      · have hp_eq : ps[idx₂]?.getD 0 = ps[idx₂]'hidx₂ := by simp [List.getElem?_eq_getElem hidx₂]
        rw [hp_eq]
        have hp_gt : r < ps[idx₂]'hidx₂ := hgtp _ (List.getElem_mem hidx₂)
        rcases lt_trichotomy (ks[idx₁]'hidx₁) (ps[idx₂]'hidx₂) with hlt | heq | hgt
        · exact Or.inl (bBlk38_lt_bBlk38 hN hj hk_gt (by omega) (by omega) (Or.inl hlt))
        · exact Or.inl (bBlk38_lt_bBlk38 hN hj hk_gt (by omega) (by omega) (Or.inr ⟨heq, Or.inl hjr⟩))
        · exact Or.inr (bBlk38_lt_bBlk38 hN (by omega) hp_gt (by omega) (by omega) (Or.inl hgt))
  have hhead : ∀ (ha : as ≠ []) (hb : bs ≠ []), ListLT (as.head ha) (bs.head hb) := by
    intro _ _
    exact aBlk38_lt_aBlk38 hN hjr
  obtain ⟨us, vs, hmerge, hu_lt_bs⟩ := merge_exists (as.length + bs.length) as bs rfl
    (fun _ => larsonBlocks_ne_nil N j ks) hpwa hpwb hnea hneb hcomp hhead
  have ⟨hfu, hfv⟩ := merge_flatten hmerge
  have ⟨hvl_le_ul, hul_le_vl1, hul_le_al, hvl_pos⟩ := merge_lengths hmerge
  have hvl_ge1 : 1 ≤ vs.length := hvl_pos (larsonBlocks_ne_nil N r ps)
  have hal_eq : as.length = j + 1 := by rw [larsonBlocks_length, hlk]
  have ⟨hneu, hnev⟩ := merge_nonempty hmerge hnea hneb
  have hpw_inter : (interact us vs).Pairwise (· < ·) := merge_pairwise_interact hmerge hpwa hpwb hneb
  have ⟨hc_sub, hd_sub⟩ := accLengths_subset_of_merge hmerge 0
  -- Decompose `us = u0 :: us'` and `vs = v0 :: vs'`.
  cases hus : us with
  | nil => rw [hus] at hvl_le_ul; simp only [List.length_nil] at hvl_le_ul; omega
  | cons u0 us' =>
    cases hvs : vs with
    | nil => simp [hvs] at hvl_ge1
    | cons v0 vs' =>
      rw [hus] at hvl_le_ul hul_le_vl1 hul_le_al
      rw [hvs] at hvl_le_ul hul_le_vl1 hvl_ge1
      let l := (u0 :: us').length + (v0 :: vs').length - 1
      have hl1 : 1 ≤ l := by dsimp only [l]; simp; omega
      have hl_le : l ≤ 2 * j + 1 := by dsimp only [l]; omega
      have hka_eq : kaOfForm l = (u0 :: us').length := by
        dsimp only [l, kaOfForm]; omega
      have hkb_eq : kbOfForm l = (v0 :: vs').length := by
        dsimp only [l, kbOfForm]; omega
      -- Key fact: `u0 < d^r`! Because `u0` is the first block of `us` and `hu_lt_bs` gives
      -- `ListLT u0 (aBlk38 N r)`; any element of `u0` lies in some block of `as`, and any block
      -- of `as` that is `< aBlk38 N r` was allocated at stage `< r`, hence `< d^r`!
      have hu0_lt_a_r : ListLT u0 (aBlk38 N r) := by
        have h := hu_lt_bs (by rw [hus]; exact List.cons_ne_nil _ _) (larsonBlocks_ne_nil N r ps)
        simpa only [hus, bs, larsonBlocks, List.head_cons] using h
      have hu0_lt_dr : ListLT u0 (nthBlock N (stageStart N r) (r + 1)) := by
        intro x hx y hy
        -- `x ∈ u0 ⊆ us.flatten = as.flatten`, so `x ∈ w` for some block `w ∈ as`.
        have hx_as : x ∈ as.flatten := by
          rw [← hfu, hus, List.flatten_cons]; exact List.mem_append_left _ hx
        rw [List.mem_flatten] at hx_as
        obtain ⟨w, hw_mem, hxw⟩ := hx_as
        simp only [as, larsonBlocks, List.mem_cons, List.mem_map, List.mem_range] at hw_mem
        rcases hw_mem with rfl | ⟨idx, hidx, rfl⟩
        · exact nthBlock_listLT hN (by
            have h1 := aBlk38_end_le_stageStart_succ N j
            have h2 := stageStart_mono N (by omega : j + 1 ≤ r)
            omega) x hxw y hy
        · have hk_eq : ks[idx]?.getD 0 = ks[idx]'hidx := by simp [List.getElem?_eq_getElem hidx]
          rw [hk_eq] at hxw
          have hk_gt : j < ks[idx]'hidx := hgtk _ (List.getElem_mem hidx)
          have hkr : ks[idx]'hidx < r := by
            by_contra hge; push Not at hge
            -- If `r ≤ ks[idx]`, then `aBlk38 N r < bBlk38 N (idx + 1) j (ks[idx])`, contradicting `hu0_lt_a_r`!
            obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (aBlk38 N r) (aBlk38_ne_nil hN r)
            have h1 : x < z := hu0_lt_a_r x hx z hz
            have h2 : z < x := aBlk38_lt_bBlk38 hN hge z hz x hxw
            omega
          exact nthBlock_listLT hN (by
            have h1 := bStart38_end_le_stageStart_succ hN (i := idx + 1) hj hk_gt (by omega) (by omega)
            have h2 := stageStart_mono N (by omega : ks[idx]'hidx + 1 ≤ r)
            omega) x hxw y hy
      -- Now assemble `FormBody (kaOfForm l) (kbOfForm l) (larsonElem N j ks) (larsonElem N r ps) zs`.
      let c := accLengths 0 (u0 :: us')
      let d := accLengths 0 (v0 :: vs')
      let zs := c ++ u0 ++ d ++ v0 ++ interact us' vs'
      have hc_in_dj : ∀ z ∈ c, z ∈ nthBlock N (stageStart N j) (j + 1) := by
        intro z hz
        have h1 := hc_sub z (by rw [hus]; exact hz)
        rw [accLengths_larsonBlocks hN hlk] at h1
        exact h1
      have hd_in_dr : ∀ z ∈ d, z ∈ nthBlock N (stageStart N r) (r + 1) := by
        intro z hz
        have h1 := hd_sub z (by rw [hvs]; exact hz)
        rw [accLengths_larsonBlocks hN hlp] at h1
        exact h1
      have hpw_c : c.Pairwise (· < ·) := by
        dsimp only [c]
        exact pairwise_lt_accLengths_aux 0 (u0 :: us') (by rw [← hus]; exact hneu)
      have hpw_d : d.Pairwise (· < ·) := by
        dsimp only [d]
        exact pairwise_lt_accLengths_aux 0 (v0 :: vs') (by rw [← hvs]; exact hnev)
      have hlt_c_u0 : ListLT c u0 := by
        intro x hx y hy
        have hx' := hc_in_dj x hx
        have hy_as : y ∈ as.flatten := by
          rw [← hfu, hus, List.flatten_cons]; exact List.mem_append_left _ hy
        rw [List.mem_flatten] at hy_as
        obtain ⟨w, hw_mem, hyw⟩ := hy_as
        simp only [as, larsonBlocks, List.mem_cons, List.mem_map, List.mem_range] at hw_mem
        rcases hw_mem with rfl | ⟨idx, hidx, rfl⟩
        · exact nthBlock_listLT hN (by omega) x hx' y hyw
        · have hk_eq : ks[idx]?.getD 0 = ks[idx]'hidx := by simp [List.getElem?_eq_getElem hidx]
          rw [hk_eq] at hyw
          have hk_gt : j < ks[idx]'hidx := hgtk _ (List.getElem_mem hidx)
          exact nthBlock_listLT hN (by
            have h1 := aBlk38_end_le_stageStart_succ N j
            have h2 := stageStart_mono N (by omega : j + 1 ≤ ks[idx]'hidx)
            simp only [bStart38]; omega) x hx' y hyw
      have hlt_u0_d : ListLT u0 d := fun x hx y hy => hu0_lt_dr x hx y (hd_in_dr y hy)
      have hlt_d_v0 : ListLT d v0 := by
        intro x hx y hy
        have hx' := hd_in_dr x hx
        have hy_bs : y ∈ bs.flatten := by
          rw [← hfv, hvs, List.flatten_cons]; exact List.mem_append_left _ hy
        rw [List.mem_flatten] at hy_bs
        obtain ⟨w, hw_mem, hyw⟩ := hy_bs
        simp only [bs, larsonBlocks, List.mem_cons, List.mem_map, List.mem_range] at hw_mem
        rcases hw_mem with rfl | ⟨idx, hidx, rfl⟩
        · exact nthBlock_listLT hN (by omega) x hx' y hyw
        · have hp_eq : ps[idx]?.getD 0 = ps[idx]'hidx := by simp [List.getElem?_eq_getElem hidx]
          rw [hp_eq] at hyw
          have hp_gt : r < ps[idx]'hidx := hgtp _ (List.getElem_mem hidx)
          exact nthBlock_listLT hN (by
            have h1 := aBlk38_end_le_stageStart_succ N r
            have h2 := stageStart_mono N (by omega : r + 1 ≤ ps[idx]'hidx)
            simp only [bStart38]; omega) x hx' y hyw
      -- Unpack `hpw_inter : (u0 ++ v0 ++ interact us' vs').Pairwise (· < ·)`.
      rw [hus, hvs, interact, List.append_assoc, pairwise_lt_append] at hpw_inter
      rw [pairwise_lt_append] at hpw_inter
      have hpw_u0 : u0.Pairwise (· < ·) := hpw_inter.1
      have hpw_v0 : v0.Pairwise (· < ·) := hpw_inter.2.1.1
      have hpw_rest : (interact us' vs').Pairwise (· < ·) := hpw_inter.2.1.2.1
      have hlt_v0_rest : ListLT v0 (interact us' vs') := hpw_inter.2.1.2.2
      have hpw_zs : zs.Pairwise (· < ·) := by
        dsimp only [zs]
        simp only [List.append_assoc, pairwise_lt_append]
        have hv0_ne : v0 ≠ [] := hnev v0 (by rw [hvs]; exact List.mem_cons_self)
        have hd_ne : d ≠ [] := by simp [d, accLengths]
        have hu0_ne : u0 ≠ [] := hneu u0 (by rw [hus]; exact List.mem_cons_self)
        have hlt_d_rest : ListLT d (v0 ++ interact us' vs') :=
          listLT_append_right.mpr ⟨hlt_d_v0, listLT_trans hv0_ne hlt_d_v0 hlt_v0_rest⟩
        have hlt_u0_rest : ListLT u0 (d ++ (v0 ++ interact us' vs')) :=
          listLT_append_right.mpr ⟨hlt_u0_d, listLT_trans hd_ne hlt_u0_d hlt_d_rest⟩
        have hlt_c_rest : ListLT c (u0 ++ (d ++ (v0 ++ interact us' vs'))) :=
          listLT_append_right.mpr ⟨hlt_c_u0, listLT_trans hu0_ne hlt_c_u0 hlt_u0_rest⟩
        exact ⟨hpw_c, ⟨hpw_u0, ⟨hpw_d, ⟨hpw_v0, hpw_rest, hlt_v0_rest⟩, hlt_d_rest⟩,
          hlt_u0_rest⟩, hlt_c_rest⟩
      have hlen_lt : (larsonElem N j ks).length < (larsonElem N r ps).length := by
        rw [larsonElem_length hN hlk, larsonElem_length hN hlp]
        exact dVal38_diag_strictMono hN hjr
      have hfb : FormBody (kaOfForm l) (kbOfForm l) (larsonElem N j ks) (larsonElem N r ps) zs := by
        refine ⟨hlen_lt, u0, us', v0, vs', ?_, ?_, ?_, ?_, ?_, ?_, rfl, hpw_zs⟩
        · rw [← hus]; exact hfu.symm
        · rw [← hvs]; exact hfv.symm
        · rw [← hus]; exact hneu
        · rw [← hvs]; exact hnev
        · exact hka_eq.symm
        · exact hkb_eq.symm
      have hfp : FormPair l (larsonElem N j ks) (larsonElem N r ps) := ⟨hl1, zs, hfb⟩
      refine ⟨l, hl1, hl_le, hfp, ?_⟩
      rw [interScheme_eq_of_formBody hl1 hfb]
      -- Every element of `zs` was allocated at stage `≥ j`, hence has index `≥ stageStart N j ≥ 2*j + 2 > l`!
      have hstage_ge_l : l < stageStart N j := by
        have := stageStart_ge N j; omega
      have hblock_ok : ∀ {s len : ℕ}, l < s →
          ∀ z ∈ nthBlock N s len, Nat.nth (· ∈ N) l < z ∧ z ∈ N := fun hs z hz =>
        ⟨nthBlock_gt_nth hN hs z hz, nthBlock_mem hN _ _ z hz⟩
      have has_ok : ∀ z ∈ as.flatten, Nat.nth (· ∈ N) l < z ∧ z ∈ N := by
        intro z hz
        rw [List.mem_flatten] at hz
        obtain ⟨w, hw_mem, hzw⟩ := hz
        simp only [as, larsonBlocks, List.mem_cons, List.mem_map, List.mem_range] at hw_mem
        rcases hw_mem with rfl | ⟨idx, hidx, rfl⟩
        · exact hblock_ok (by omega) z hzw
        · have hk_eq : ks[idx]?.getD 0 = ks[idx]'hidx := by simp [List.getElem?_eq_getElem hidx]
          rw [hk_eq] at hzw
          have hk_gt : j < ks[idx]'hidx := hgtk _ (List.getElem_mem hidx)
          have hst := stageStart_mono N (by omega : j ≤ ks[idx]'hidx)
          exact hblock_ok (by simp only [bStart38]; omega) z hzw
      have hbs_ok : ∀ z ∈ bs.flatten, Nat.nth (· ∈ N) l < z ∧ z ∈ N := by
        intro z hz
        rw [List.mem_flatten] at hz
        obtain ⟨w, hw_mem, hzw⟩ := hz
        simp only [bs, larsonBlocks, List.mem_cons, List.mem_map, List.mem_range] at hw_mem
        rcases hw_mem with rfl | ⟨idx, hidx, rfl⟩
        · have hst := stageStart_mono N (le_of_lt hjr)
          exact hblock_ok (by omega) z hzw
        · have hp_eq : ps[idx]?.getD 0 = ps[idx]'hidx := by simp [List.getElem?_eq_getElem hidx]
          rw [hp_eq] at hzw
          have hp_gt : r < ps[idx]'hidx := hgtp _ (List.getElem_mem hidx)
          have hst := stageStart_mono N (by omega : j ≤ ps[idx]'hidx)
          exact hblock_ok (by simp only [bStart38]; omega) z hzw
      intro z hz
      dsimp only [zs] at hz
      simp only [List.mem_append, mem_interact_iff] at hz
      rcases hz with (((h | h) | h) | h) | (h | h)
      · exact hblock_ok hstage_ge_l z (hc_in_dj z h)
      · exact has_ok z (by rw [← hfu, hus, List.flatten_cons]; exact List.mem_append_left _ h)
      · have hst := stageStart_mono N (le_of_lt hjr)
        exact hblock_ok (by omega) z (hd_in_dr z h)
      · exact hbs_ok z (by rw [← hfv, hvs, List.flatten_cons]; exact List.mem_append_left _ h)
      · exact has_ok z (by rw [← hfu, hus, List.flatten_cons]; exact List.mem_append_right _ h)
      · exact hbs_ok z (by rw [← hfv, hvs, List.flatten_cons]; exact List.mem_append_right _ h)

end Erdos590Larson
