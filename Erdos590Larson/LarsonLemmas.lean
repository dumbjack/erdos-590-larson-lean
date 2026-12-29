module

public import Erdos590Larson.InteractionScheme
public import Mathlib.Data.Nat.Nth

@[expose] public section

/-!
# Larson's Lemmas 3.6, 3.7, and 3.8

We formalize the three core combinatorial lemmas of Jean Larson (1973):
- `larson_lemma_3_6`: Diagonalizing the Nash–Williams partition theorem over all forms `l ≥ 1`.
- `larson_lemma_3_7`: For any infinite `N ⊆ ℕ`, `l ≥ 1`, and `m : ℕ`, constructing an `m`-element
  set of strictly sorted lists whose every pair has form `l` with interaction scheme inside `N`.
- `larson_lemma_3_8`: For any infinite `N ⊆ ℕ`, constructing a family `X` of strictly sorted
  lists indexed by `(j, k_1, ..., k_j)` (`j ≥ 1`, `j < k_1 < ... < k_j`) such that every pair
  of different lengths has form `l ≥ 1` with `enum N l < interScheme l x y ⊆ N`.
-/

namespace Erdos590Larson

open Set
open scoped Classical

/-! ### Helper: Block Allocation in an Infinite Set `N ⊆ ℕ` -/

/-- A contiguous block of `len` elements of an infinite set `N`, starting at enumeration index `start`. -/
noncomputable def nthBlock (N : Set ℕ) (start len : ℕ) : List ℕ :=
  (List.range len).map fun t => Nat.nth (· ∈ N) (start + t)

lemma nthBlock_length (N : Set ℕ) (start len : ℕ) :
    (nthBlock N start len).length = len := by
  simp [nthBlock]

lemma nthBlock_ne_nil (N : Set ℕ) (start : ℕ) {len : ℕ} (hlen : 0 < len) :
    nthBlock N start len ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [nthBlock_length] at this
  simp at this
  omega

lemma nthBlock_mem {N : Set ℕ} (hN : N.Infinite) (start len : ℕ) :
    ∀ x ∈ nthBlock N start len, x ∈ N := by
  intro x hx
  simp only [nthBlock, List.mem_map, List.mem_range] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact Nat.nth_mem_of_infinite hN (start + t)

lemma nthBlock_pairwise {N : Set ℕ} (hN : N.Infinite) (start len : ℕ) :
    (nthBlock N start len).Pairwise (· < ·) := by
  unfold nthBlock
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ List.pairwise_lt_range
  intro a b hab
  exact Nat.nth_strictMono hN (by omega : start + a < start + b)

lemma nthBlock_listLT {N : Set ℕ} (hN : N.Infinite) {s₁ l₁ s₂ l₂ : ℕ}
    (hle : s₁ + l₁ ≤ s₂) :
    ListLT (nthBlock N s₁ l₁) (nthBlock N s₂ l₂) := by
  intro x hx y hy
  simp only [nthBlock, List.mem_map, List.mem_range] at hx hy
  obtain ⟨t₁, ht₁, rfl⟩ := hx
  obtain ⟨t₂, _, rfl⟩ := hy
  exact Nat.nth_strictMono hN (by omega : s₁ + t₁ < s₂ + t₂)

lemma nthBlock_gt_nth {N : Set ℕ} (hN : N.Infinite) {r start len : ℕ} (hr : r < start) :
    ∀ x ∈ nthBlock N start len, Nat.nth (· ∈ N) r < x := by
  intro x hx
  simp only [nthBlock, List.mem_map, List.mem_range] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact Nat.nth_strictMono hN (by omega : r < start + t)

lemma nth_le_self_of_infinite {N : Set ℕ} (hN : N.Infinite) (k : ℕ) :
    k ≤ Nat.nth (· ∈ N) k :=
  (Nat.nth_strictMono hN).id_le k

/-! ### Larson's Lemma 3.6 -/

/-- **Larson's Lemma 3.6**:
Given any 2-coloring `col : List ℕ → List ℕ → Bool` on pairs of lists, there exist an
infinite set `N ⊆ ℕ` and a sequence of colors `j : ℕ → Bool` such that for every `l ≥ 1`
and every pair `(xs, ys)` of form `l`, if every element of `interScheme l xs ys` lies in `N`
and is strictly greater than `Nat.nth (· ∈ N) l`, then `col xs ys = j l`. -/
theorem larson_lemma_3_6 (col : List ℕ → List ℕ → Bool) :
    ∃ (N : Set ℕ) (j : ℕ → Bool),
      N.Infinite ∧
      ∀ (l : ℕ) (xs ys : List ℕ),
        FormPair l xs ys →
        (∀ z ∈ interScheme l xs ys, Nat.nth (· ∈ N) l < z ∧ z ∈ N) →
        col xs ys = j l := by
  -- For each `l`, induce a 2-coloring on `formFamily l`.
  let colForm (l : ℕ) (s : Finset ℕ) : Bool :=
    if h : s ∈ formFamily l then
      col (Classical.choose h) (Classical.choose (Classical.choose_spec h))
    else false
  have hcolForm_eq : ∀ {l : ℕ} {xs ys : List ℕ} (hp : FormPair l xs ys),
      colForm l (interScheme l xs ys).toFinset = col xs ys := by
    intro l xs ys hp
    have hmem : (interScheme l xs ys).toFinset ∈ formFamily l :=
      interScheme_toFinset_mem_formFamily hp
    simp only [colForm, hmem, ↓reduceDIte]
    set xs' := Classical.choose hmem
    set ys' := Classical.choose (Classical.choose_spec hmem)
    obtain ⟨zs', hfb', hfeq⟩ := Classical.choose_spec (Classical.choose_spec hmem)
    have hhp' : FormPair l xs' ys' := ⟨hp.1, zs', hfb'⟩
    have hzs'_eq : interScheme l xs' ys' = zs' := interScheme_eq_of_formBody hp.1 hfb'
    have hfeq' : (interScheme l xs ys).toFinset = (interScheme l xs' ys').toFinset := by
      rw [hzs'_eq]; exact hfeq
    have ⟨hx, hy⟩ := interScheme_injective hp hhp' hfeq'
    change col xs' ys' = col xs ys
    rw [hx, hy]
  -- Recursively construct `(n_k, A_k, j_k)` via `nash_williams_two`:
  -- `A_0 = Set.univ`, `n_0 = 0`, `j_0 = false`;
  -- at step `k + 1`, apply `nash_williams_two` for `formFamily (k + 1)` on `A_k ∩ {x | n_k < x}`
  -- to get `(j_{k+1}, A_{k+1})`, and pick `n_{k+1} = Nat.find A_{k+1}.nonempty`.
  let State := { t : ℕ × Set ℕ × Bool //
    t.2.1.Infinite ∧ t.1 ∈ t.2.1 ∧ (∀ x ∈ t.2.1, t.1 ≤ x) }
  let step (k : ℕ) (st : State) : State := by
    let tail : Set ℕ := st.1.2.1 ∩ {x | st.1.1 + 1 ≤ x}
    have htail : tail.Infinite := infinite_tail st.2.1 (st.1.1 + 1)
    let hex := nash_williams_two (thin_formFamily (k + 1)) (colForm (k + 1)) htail
    let b := Classical.choose hex
    let A := Classical.choose (Classical.choose_spec hex)
    have hAspec := Classical.choose_spec (Classical.choose_spec hex)
    let a := Nat.find hAspec.2.1.nonempty
    refine ⟨(a, A, b), hAspec.2.1, Nat.find_spec hAspec.2.1.nonempty, fun x hx => ?_⟩
    exact Nat.find_min' hAspec.2.1.nonempty hx
  let init : State := ⟨(0, Set.univ, false), Set.infinite_univ, trivial, fun _ _ => Nat.zero_le _⟩
  let seq : ℕ → State := fun k => Nat.rec init (fun k st => step k st) k
  have hsub_step : ∀ k, (seq (k + 1)).1.2.1 ⊆ (seq k).1.2.1 ∩ {x | (seq k).1.1 + 1 ≤ x} := fun k =>
    (Classical.choose_spec (Classical.choose_spec
      (nash_williams_two (thin_formFamily (k + 1)) (colForm (k + 1))
        (infinite_tail (seq k).2.1 ((seq k).1.1 + 1))))).1
  have hmono_color : ∀ k s, s ∈ formFamily (k + 1) → (s : Set ℕ) ⊆ (seq (k + 1)).1.2.1 →
      colForm (k + 1) s = (seq (k + 1)).1.2.2 := fun k s hs hsub =>
    (Classical.choose_spec (Classical.choose_spec
      (nash_williams_two (thin_formFamily (k + 1)) (colForm (k + 1))
        (infinite_tail (seq k).2.1 ((seq k).1.1 + 1))))).2.2 s hs hsub
  have hanti_A : ∀ {i k}, i ≤ k → (seq k).1.2.1 ⊆ (seq i).1.2.1 := by
    intro i k hik
    induction hik with
    | refl => exact Subset.rfl
    | @step r _ ih => exact (hsub_step r).trans (Set.inter_subset_left.trans ih)
  have hstrict_n : StrictMono (fun k => (seq k).1.1) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hmem : (seq (k + 1)).1.1 ∈ (seq (k + 1)).1.2.1 := (seq (k + 1)).2.2.1
    have hgt : (seq k).1.1 + 1 ≤ (seq (k + 1)).1.1 := (hsub_step k hmem).2
    omega
  let N : Set ℕ := Set.range (fun k => (seq k).1.1)
  have hNinf : N.Infinite := Set.infinite_range_of_injective hstrict_n.injective
  have hnth_eq : ∀ k, Nat.nth (· ∈ N) k = (seq k).1.1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hmem : Nat.nth (· ∈ N) k ∈ N := Nat.nth_mem_of_infinite hNinf k
      obtain ⟨r, hr⟩ := hmem
      have hle : k ≤ r := by
        by_contra hlt; push Not at hlt
        have h1 := ih r hlt
        have h2 : Nat.nth (· ∈ N) r < Nat.nth (· ∈ N) k := Nat.nth_strictMono hNinf hlt
        dsimp only at hr
        rw [h1, hr] at h2
        omega
      have hge : r ≤ k := by
        by_contra hlt; push Not at hlt
        have hmem_k : (seq k).1.1 ∈ N := ⟨k, rfl⟩
        have hcount : Nat.nth (· ∈ N) (Nat.count (· ∈ N) (seq k).1.1) = (seq k).1.1 :=
          Nat.nth_count hmem_k
        set c := Nat.count (· ∈ N) (seq k).1.1
        have hck : c < k := by
          have : Nat.nth (· ∈ N) c < Nat.nth (· ∈ N) k := by
            rw [hcount, ← hr]; exact hstrict_n hlt
          exact (Nat.nth_strictMono hNinf).lt_iff_lt.mp this
        have hih := ih c hck
        have hce : c = k := hstrict_n.injective (hih.symm.trans hcount)
        omega
      have hrk : r = k := by omega
      rw [← hr, hrk]
  refine ⟨N, fun k => (seq k).1.2.2, hNinf, fun l xs ys hp hall => ?_⟩
  have hl : 1 ≤ l := hp.1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hsub : ((interScheme (k + 1) xs ys).toFinset : Set ℕ) ⊆ (seq (k + 1)).1.2.1 := by
    intro z hz
    have hz_list : z ∈ interScheme (k + 1) xs ys := List.mem_toFinset.mp (Finset.mem_coe.mp hz)
    have ⟨hgt, hzN⟩ := hall z hz_list
    obtain ⟨r, hr⟩ := hzN
    rw [hnth_eq (k + 1), ← hr] at hgt
    have hkr : k + 1 < r := hstrict_n.lt_iff_lt.mp hgt
    rw [← hr]
    exact hanti_A (le_of_lt hkr) (seq r).2.2.1
  rw [← hcolForm_eq hp]
  exact hmono_color k _ (interScheme_toFinset_mem_formFamily hp) hsub

/-! ### Larson's Lemma 3.7 -/

/-- Cumulative cursor for a list of block lengths: returns the starting offset of each block. -/
def scanOffsets (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | l :: ls => start :: scanOffsets (start + l) ls

lemma scanOffsets_length (start : ℕ) (ls : List ℕ) :
    (scanOffsets start ls).length = ls.length := by
  induction ls generalizing start with
  | nil => rfl
  | cons l ls ih => simp [scanOffsets, ih]

lemma scanOffsets_ge (start : ℕ) (ls : List ℕ) :
    ∀ {p : ℕ} (hp : p < ls.length),
      start ≤ (scanOffsets start ls)[p]'(by rw [scanOffsets_length]; exact hp) := by
  induction ls generalizing start with
  | nil => intro _ hp; simp at hp
  | cons l' ls' ih =>
    intro p hp
    cases p with
    | zero => simp [scanOffsets]
    | succ p' =>
      simp only [scanOffsets, List.getElem_cons_succ]
      exact le_trans (Nat.le_add_right start l') (ih (start + l') (by simpa using hp))

/-- If `i < j < ls.length`, the `i`-th interval ends before the `j`-th interval starts. -/
lemma scanOffsets_step_le (start : ℕ) (ls : List ℕ) :
    ∀ {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length),
      i < j →
      (scanOffsets start ls)[i]'(by rw [scanOffsets_length]; exact hi) + ls[i] ≤
      (scanOffsets start ls)[j]'(by rw [scanOffsets_length]; exact hj) := by
  induction ls generalizing start with
  | nil => intro _ _ hi; simp at hi
  | cons l ls ih =>
    intro i j hi hj hij
    cases j with
    | zero => omega
    | succ j' =>
      cases i with
      | zero =>
        simp only [scanOffsets, List.getElem_cons_zero, List.getElem_cons_succ]
        exact scanOffsets_ge (start + l) ls (by simpa using hj)
      | succ i' =>
        simp only [scanOffsets, List.getElem_cons_succ]
        exact ih (start + l) (by simpa using hi) (by simpa using hj) (by omega)

/-- **Larson's Lemma 3.7**:
For any infinite `N ⊆ ℕ`, `l ≥ 1`, and `m : ℕ`, there is an `m`-element family
`x : Fin m → List ℕ` of strictly sorted lists such that for all `i < j`,
`FormPair l (x i) (x j)` and every element of `interScheme l (x i) (x j)` belongs to `N`. -/
theorem larson_lemma_3_7 {N : Set ℕ} (hN : N.Infinite) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    ∃ x : Fin m → List ℕ,
      (∀ i, (x i).Pairwise (· < ·)) ∧
      (∀ i j : Fin m, i < j →
        FormPair l (x i) (x j) ∧ ∀ z ∈ interScheme l (x i) (x j), z ∈ N) := by
  let k := kbOfForm l
  have hk : 1 ≤ k := kbOfForm_pos hl
  let e : ℕ → ℕ := Nat.nth (· ∈ N)
  have he_mono : StrictMono e := Nat.nth_strictMono hN
  have he_ge : ∀ r, r ≤ e r := fun r => he_mono.id_le r
  -- Stage 1: allocate `d^0, a^0_0, d^1, a^1_0, ..., d^{m-1}, a^{m-1}_0` sequentially starting at index 1.
  -- `dStart i` is the start index of `d^i` (length `k + 1`),
  -- `a0Start i` is the start index of `a^i_0` (length `e (dStart i)`).
  let s1Cursor : ℕ → ℕ := fun n =>
    Nat.rec 1 (fun i cur => cur + (k + 1) + e cur) n
  have hs1_step : ∀ i, s1Cursor (i + 1) = s1Cursor i + (k + 1) + e (s1Cursor i) := fun _ => rfl
  have hs1_ge1 : ∀ i, 1 ≤ s1Cursor i := by
    intro i; induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hs1_step]; omega
  have hs1_mono : ∀ {i j}, i ≤ j → s1Cursor i ≤ s1Cursor j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step r _ ih => rw [hs1_step]; omega
  -- `dVal i r = e (s1Cursor i + r)` for `r < k + 1` (0-indexed: `r = 0, ..., k`).
  let dVal (i r : ℕ) : ℕ := e (s1Cursor i + r)
  let dList (i : ℕ) : List ℕ := nthBlock N (s1Cursor i) (k + 1)
  -- Block lengths for `(i, r)` (`r = 0, ..., k`):
  -- `r = 0`: `dVal i 0`; `r = r' + 1`: `dVal i (r' + 1) - dVal i r'`.
  let blkLen (i r : ℕ) : ℕ :=
    match r with
    | 0 => dVal i 0
    | r' + 1 => dVal i (r' + 1) - dVal i r'
  have hblkLen_pos : ∀ i r, 0 < blkLen i r := by
    intro i r
    cases r with
    | zero =>
      change 0 < e (s1Cursor i + 0)
      have h1 := hs1_ge1 i
      have h2 := he_ge (s1Cursor i + 0)
      omega
    | succ r' =>
      change 0 < e (s1Cursor i + (r' + 1)) - e (s1Cursor i + r')
      have hlt : e (s1Cursor i + r') < e (s1Cursor i + (r' + 1)) := he_mono (by omega)
      omega
  -- Stage 2 & 3: build a flat list of `(i, r)` slots in Larson's exact order:
  -- For `r = 1, ..., k - 1`: `(0, r), (1, r), ..., (m - 1, r)`.
  -- For `r = k` (REVERSED!): `(m - 1, k), (m - 2, k), ..., (0, k)`.
  -- We map each `(r, pos)` (`1 ≤ r ≤ k`, `pos < m`) to flat index `(r - 1) * m + pos`!
  let slotPair (idx : ℕ) : ℕ × ℕ :=
    let r := idx / m + 1
    let pos := idx % m
    if r = k then (m - 1 - pos, r) else (pos, r)
  let totalSlots := k * m
  let slotLens : List ℕ := (List.range totalSlots).map fun idx =>
    let p := slotPair idx
    blkLen p.1 p.2
  let slotStarts : List ℕ := scanOffsets (s1Cursor m) slotLens
  have hslotLens_len : slotLens.length = totalSlots := by simp [slotLens]
  have hslotStarts_len : slotStarts.length = totalSlots := by
    rw [scanOffsets_length, hslotLens_len]
  -- Index of `(i, r)` (`i < m`, `1 ≤ r ≤ k`) in `slotLens`:
  let idxOf (i r : ℕ) : ℕ :=
    (r - 1) * m + (if r = k then m - 1 - i else i)
  have hidxOf_lt : ∀ {i r}, i < m → 1 ≤ r → r ≤ k → idxOf i r < totalSlots := by
    intro i r hi hr1 hrk
    dsimp only [idxOf, totalSlots]
    split_ifs
    · have : (r - 1) * m + (m - 1 - i) < (r - 1 + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right m (by omega))
    · have : (r - 1) * m + i < (r - 1 + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right m (by omega))
  have hslotPair_idxOf : ∀ {i r}, i < m → 1 ≤ r → r ≤ k → slotPair (idxOf i r) = (i, r) := by
    intro i r hi hr1 hrk
    have hm : 0 < m := by omega
    dsimp only [slotPair, idxOf]
    by_cases hr_eq : r = k
    · simp only [hr_eq, ↓reduceIte]
      have hdiv : ((k - 1) * m + (m - 1 - i)) / m = k - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 - i < m), Nat.add_zero]
      have hmod : ((k - 1) * m + (m - 1 - i)) % m = m - 1 - i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 1 - i < m)]
      rw [hdiv, hmod]
      have hk1 : k - 1 + 1 = k := by omega
      simp only [hk1, ↓reduceIte]
      exact Prod.ext (by omega) rfl
    · simp only [hr_eq, ↓reduceIte]
      have hdiv : ((r - 1) * m + i) / m = r - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, Nat.add_zero]
      have hmod : ((r - 1) * m + i) % m = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      rw [hdiv, hmod]
      have hr' : r - 1 + 1 = r := by omega
      simp only [hr', hr_eq, ↓reduceIte]
  -- Define `aBlk i r` for `i < m` and `r ≤ k`:
  let aStart (i r : ℕ) : ℕ :=
    if h : i < m ∧ 1 ≤ r ∧ r ≤ k then
      slotStarts[idxOf i r]'(by rw [hslotStarts_len]; exact hidxOf_lt h.1 h.2.1 h.2.2)
    else s1Cursor i + (k + 1)
  let aBlk (i r : ℕ) : List ℕ := nthBlock N (aStart i r) (blkLen i r)
  have haBlk_len : ∀ i r, (aBlk i r).length = blkLen i r := fun i r => nthBlock_length N _ _
  have haBlk_ne : ∀ i r, aBlk i r ≠ [] := fun i r => nthBlock_ne_nil N _ (hblkLen_pos i r)
  have haBlk_pw : ∀ i r, (aBlk i r).Pairwise (· < ·) := fun i r => nthBlock_pairwise hN _ _
  have haBlk_mem : ∀ i r, ∀ z ∈ aBlk i r, z ∈ N := fun i r => nthBlock_mem hN _ _
  -- Key ordering properties of `aStart`:
  have haStart_ge_s1m : ∀ {i r}, i < m → 1 ≤ r → r ≤ k → s1Cursor m ≤ aStart i r := by
    intro i r hi hr1 hrk
    have hcond : i < m ∧ 1 ≤ r ∧ r ≤ k := ⟨hi, hr1, hrk⟩
    simp only [aStart, hcond]
    exact scanOffsets_ge (s1Cursor m) slotLens (by rw [hslotLens_len]; exact hidxOf_lt hi hr1 hrk)
  have haBlk_lt_of_idx : ∀ {i₁ r₁ i₂ r₂},
      i₁ < m → 1 ≤ r₁ → r₁ ≤ k → i₂ < m → 1 ≤ r₂ → r₂ ≤ k →
      idxOf i₁ r₁ < idxOf i₂ r₂ →
      ListLT (aBlk i₁ r₁) (aBlk i₂ r₂) := by
    intro i₁ r₁ i₂ r₂ hi₁ hr₁1 hr₁k hi₂ hr₂1 hr₂k hlt
    apply nthBlock_listLT hN
    have h1 : i₁ < m ∧ 1 ≤ r₁ ∧ r₁ ≤ k := ⟨hi₁, hr₁1, hr₁k⟩
    have h2 : i₂ < m ∧ 1 ≤ r₂ ∧ r₂ ≤ k := ⟨hi₂, hr₂1, hr₂k⟩
    simp only [aStart, h1, h2]
    have hstep := scanOffsets_step_le (s1Cursor m) slotLens
      (by rw [hslotLens_len]; exact hidxOf_lt hi₁ hr₁1 hr₁k)
      (by rw [hslotLens_len]; exact hidxOf_lt hi₂ hr₂1 hr₂k) hlt
    have hlen_eq : slotLens[idxOf i₁ r₁]'(by rw [hslotLens_len]; exact hidxOf_lt hi₁ hr₁1 hr₁k) =
        blkLen i₁ r₁ := by
      simp only [slotLens, List.getElem_map, List.getElem_range, hslotPair_idxOf hi₁ hr₁1 hr₁k]
    rw [hlen_eq] at hstep
    exact hstep
  have haBlk0_lt_pos : ∀ {i₁ i₂ r₂}, i₁ < m → i₂ < m → 1 ≤ r₂ → r₂ ≤ k →
      ListLT (aBlk i₁ 0) (aBlk i₂ r₂) := by
    intro i₁ i₂ r₂ hi₁ hi₂ hr₂1 hr₂k
    apply nthBlock_listLT hN
    have hnot : ¬ (i₁ < m ∧ 1 ≤ 0 ∧ 0 ≤ k) := by omega
    simp only [aStart, hnot, ↓reduceDIte]
    have h1 : s1Cursor i₁ + (k + 1) + blkLen i₁ 0 = s1Cursor (i₁ + 1) := by
      rw [hs1_step]; rfl
    rw [h1]
    exact le_trans (hs1_mono (by omega : i₁ + 1 ≤ m)) (haStart_ge_s1m hi₂ hr₂1 hr₂k)
  -- `accLengths` of `[aBlk i 0, aBlk i 1, ..., aBlk i (t - 1)]` is `nthBlock N (s1Cursor i) t`!
  have hacc_aBlk : ∀ (i t : ℕ),
      accLengths 0 ((List.range t).map (fun r => aBlk i r)) = nthBlock N (s1Cursor i) t := by
    intro i t
    -- Helper with general prefix sum:
    have hgen : ∀ (t : ℕ),
        accLengths 0 ((List.range t).map (fun r => aBlk i r)) = nthBlock N (s1Cursor i) t ∧
        (∀ ht : 0 < t, ((List.range t).map (fun r => aBlk i r)).flatten.length = dVal i (t - 1)) := by
      intro t
      induction t with
      | zero => simp [accLengths, nthBlock]
      | succ t ih =>
        have hrange : List.range (t + 1) = List.range t ++ [t] := List.range_succ
        have hacc_app : ∀ (acc : ℕ) (ls₁ ls₂ : List (List ℕ)),
            accLengths acc (ls₁ ++ ls₂) =
              accLengths acc ls₁ ++ accLengths (acc + ls₁.flatten.length) ls₂ := by
          intro acc ls₁ ls₂
          induction ls₁ generalizing acc with
          | nil => simp [accLengths]
          | cons u us ihu =>
            simp only [List.cons_append, accLengths, List.flatten_cons, List.length_append, ihu,
              Nat.add_assoc]
        cases t with
        | zero =>
          refine ⟨by simp [accLengths, nthBlock, haBlk_len, blkLen, dVal, e], fun _ => ?_⟩
          simp [haBlk_len, blkLen, dVal]
        | succ t' =>
          have hprev_len : ((List.range (t' + 1)).map (fun r => aBlk i r)).flatten.length =
              dVal i t' := ih.2 (by omega)
          have hlt_d : dVal i t' < dVal i (t' + 1) := he_mono (by omega)
          have hsum_eq : dVal i t' + blkLen i (t' + 1) = dVal i (t' + 1) := by
            simp only [blkLen]; omega
          refine ⟨?_, fun _ => ?_⟩
          · rw [hrange, List.map_append, hacc_app, ih.1, Nat.zero_add, hprev_len]
            simp only [List.map_singleton, accLengths, haBlk_len, hsum_eq]
            simp only [nthBlock, hrange, List.map_append, List.map_singleton, dVal, e]
          · rw [hrange, List.map_append, List.flatten_append, List.length_append, hprev_len]
            simp only [List.map_singleton, List.flatten_singleton, haBlk_len, hsum_eq,
              Nat.add_sub_cancel]
    exact (hgen t).1
  -- Now split on whether `l` is odd (`kaOfForm l = k`) or even (`kaOfForm l = k + 1`).
  by_cases heven : kaOfForm l = k
  · -- Odd form `l = 2k - 1`: `x i = (List.range k).map (aBlk i) |>.flatten` (length `dVal i (k - 1)`).
    let x : Fin m → List ℕ := fun i => ((List.range k).map (fun r => aBlk i.1 r)).flatten
    refine ⟨x, ?_, ?_⟩
    · intro i
      -- `x i` is a concatenation of strictly increasing blocks `aBlk i 0 < aBlk i 1 < ... < aBlk i (k - 1)`.
      have hpw_range : ∀ t, t ≤ k → (((List.range t).map (fun r => aBlk i.1 r)).flatten).Pairwise (· < ·) := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          rw [List.range_succ, List.map_append, List.flatten_append, pairwise_lt_append]
          refine ⟨ih (by omega), by simpa using haBlk_pw i.1 t, ?_⟩
          intro u hu v hv
          simp only [List.mem_flatten, List.mem_map, List.mem_range] at hu
          obtain ⟨w, ⟨r, hr, rfl⟩, hur⟩ := hu
          simp only [List.map_singleton, List.flatten_singleton] at hv
          cases r with
          | zero => exact haBlk0_lt_pos i.2 i.2 (by omega) (by omega) u hur v hv
          | succ r' =>
            apply haBlk_lt_of_idx i.2 (by omega) (by omega) i.2 (by omega) (by omega) _ u hur v hv
            dsimp only [idxOf]
            have hr_lt : r' + 1 < k := by omega
            have hne1 : r' + 1 ≠ k := by omega
            simp only [hne1, ↓reduceIte]
            split_ifs
            · have : (r' + 1 - 1) * m + i.1 < (r' + 1) * m := by
                have hmul : (r' + 1) * m = r' * m + m := by rw [Nat.add_mul, Nat.one_mul]
                simp only [Nat.add_sub_cancel]; omega
              have hle : (r' + 1) * m ≤ (t - 1) * m := Nat.mul_le_mul_right m (by omega)
              omega
            · have : (r' + 1 - 1) * m + i.1 < (r' + 1) * m := by
                have hmul : (r' + 1) * m = r' * m + m := by rw [Nat.add_mul, Nat.one_mul]
                simp only [Nat.add_sub_cancel]; omega
              have hle : (r' + 1) * m ≤ (t - 1) * m := Nat.mul_le_mul_right m (by omega)
              omega
      exact hpw_range k le_rfl
    · intro i j hij
      let as_full := (List.range k).map (fun r => aBlk i.1 r)
      let bs_full := (List.range k).map (fun r => aBlk j.1 r)
      let as_tail := (List.range (k - 1)).map (fun r => aBlk i.1 (r + 1))
      let bs_tail := (List.range (k - 1)).map (fun r => aBlk j.1 (r + 1))
      have has_eq : as_full = aBlk i.1 0 :: as_tail := by
        dsimp only [as_full, as_tail]
        have hk' : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk', List.range_succ_eq_map]
        simp [List.map_map]
      have hbs_eq : bs_full = aBlk j.1 0 :: bs_tail := by
        dsimp only [bs_full, bs_tail]
        have hk' : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk', List.range_succ_eq_map]
        simp [List.map_map]
      let c := accLengths 0 (aBlk i.1 0 :: as_tail)
      let d := accLengths 0 (aBlk j.1 0 :: bs_tail)
      let zs := c ++ aBlk i.1 0 ++ d ++ aBlk j.1 0 ++ interact as_tail bs_tail
      have hc_eq : c = nthBlock N (s1Cursor i.1) k := by
        dsimp only [c]; rw [← has_eq]; exact hacc_aBlk i.1 k
      have hd_eq : d = nthBlock N (s1Cursor j.1) k := by
        dsimp only [d]; rw [← hbs_eq]; exact hacc_aBlk j.1 k
      have hlen_lt : (x i).length < (x j).length := by
        have hi_len : (x i).length = dVal i.1 (k - 1) := by
          have hlast := accLengths_getLast 0 (aBlk i.1 0) as_tail
          simp only [Nat.zero_add] at hlast
          have h1 : (x i).length = (aBlk i.1 0 :: as_tail).flatten.length := by
            dsimp only [x]; rw [← has_eq]
          rw [h1, ← hlast]
          change c.getLast _ = dVal i.1 (k - 1)
          simp only [hc_eq, nthBlock]
          rw [List.getLast_eq_getElem]
          simp [dVal, e]
        have hj_len : (x j).length = dVal j.1 (k - 1) := by
          have hlast := accLengths_getLast 0 (aBlk j.1 0) bs_tail
          simp only [Nat.zero_add] at hlast
          have h1 : (x j).length = (aBlk j.1 0 :: bs_tail).flatten.length := by
            dsimp only [x]; rw [← hbs_eq]
          rw [h1, ← hlast]
          change d.getLast _ = dVal j.1 (k - 1)
          simp only [hd_eq, nthBlock]
          rw [List.getLast_eq_getElem]
          simp [dVal, e]
        rw [hi_len, hj_len]
        apply he_mono
        have h1 : s1Cursor i.1 + (k + 1) ≤ s1Cursor (i.1 + 1) := by rw [hs1_step]; omega
        have h2 : s1Cursor (i.1 + 1) ≤ s1Cursor j.1 := hs1_mono (by omega : i.1 + 1 ≤ j.1)
        omega
      have hpw_zs : zs.Pairwise (· < ·) := by
        dsimp only [zs]
        simp only [List.append_assoc, pairwise_lt_append]
        have hpw_c : c.Pairwise (· < ·) := hc_eq ▸ nthBlock_pairwise hN _ _
        have hpw_d : d.Pairwise (· < ·) := hd_eq ▸ nthBlock_pairwise hN _ _
        have hpw_inter : (interact as_tail bs_tail).Pairwise (· < ·) := by
          apply pairwise_lt_interact (by simp [as_tail, bs_tail]) (by simp [as_tail, bs_tail])
          · intro u hu; simp only [as_tail, List.mem_map, List.mem_range] at hu
            obtain ⟨r, _, rfl⟩ := hu; exact haBlk_pw i.1 (r + 1)
          · intro v hv; simp only [bs_tail, List.mem_map, List.mem_range] at hv
            obtain ⟨r, _, rfl⟩ := hv; exact haBlk_pw j.1 (r + 1)
          · intro u hu; simp only [as_tail, List.mem_map, List.mem_range] at hu
            obtain ⟨r, _, rfl⟩ := hu; exact haBlk_ne i.1 (r + 1)
          · intro v hv; simp only [bs_tail, List.mem_map, List.mem_range] at hv
            obtain ⟨r, _, rfl⟩ := hv; exact haBlk_ne j.1 (r + 1)
          · intro r hr _
            simp only [as_tail, List.length_map, List.length_range] at hr
            simp only [as_tail, bs_tail, List.getElem_map, List.getElem_range]
            apply haBlk_lt_of_idx i.2 (by omega) (by omega) j.2 (by omega) (by omega)
            dsimp only [idxOf]
            have hne : r + 1 ≠ k := by omega
            simp only [hne, ↓reduceIte]
            have : i.1 < j.1 := hij
            omega
          · intro r _ hr
            simp only [as_tail, List.length_map, List.length_range] at hr
            simp only [as_tail, bs_tail, List.getElem_map, List.getElem_range]
            apply haBlk_lt_of_idx j.2 (by omega) (by omega) i.2 (by omega) (by omega)
            dsimp only [idxOf]
            have hne1 : r + 1 ≠ k := by omega
            have hne2 : r + 1 + 1 ≠ k := by omega
            simp only [hne1, hne2, ↓reduceIte]
            have hmul : (r + 1) * m = r * m + m := by rw [Nat.add_mul, Nat.one_mul]
            simp only [Nat.add_sub_cancel]
            have : j.1 < m := j.2
            omega
        have hlt_c_a0 : ListLT c (aBlk i.1 0) := by
          rw [hc_eq]; apply nthBlock_listLT hN
          have hnot : ¬ (i.1 < m ∧ 1 ≤ 0 ∧ 0 ≤ k) := by omega
          simp only [aStart, hnot, ↓reduceDIte]; omega
        have hlt_a0_d : ListLT (aBlk i.1 0) d := by
          rw [hd_eq]; apply nthBlock_listLT hN
          have hnot : ¬ (i.1 < m ∧ 1 ≤ 0 ∧ 0 ≤ k) := by omega
          simp only [aStart, hnot, ↓reduceDIte]
          have h1 : s1Cursor i.1 + (k + 1) + blkLen i.1 0 = s1Cursor (i.1 + 1) := by
            rw [hs1_step]; rfl
          rw [h1]
          exact hs1_mono (by omega : i.1 + 1 ≤ j.1)
        have hlt_d_b0 : ListLT d (aBlk j.1 0) := by
          rw [hd_eq]; apply nthBlock_listLT hN
          have hnot : ¬ (j.1 < m ∧ 1 ≤ 0 ∧ 0 ≤ k) := by omega
          simp only [aStart, hnot, ↓reduceDIte]; omega
        have hlt_b0_inter : ListLT (aBlk j.1 0) (interact as_tail bs_tail) := by
          intro u hu v hv
          rw [mem_interact_iff] at hv
          rcases hv with h1 | h2
          · simp only [as_tail, List.mem_flatten, List.mem_map, List.mem_range] at h1
            obtain ⟨_, ⟨r, hr, rfl⟩, hvr⟩ := h1
            exact haBlk0_lt_pos j.2 i.2 (by omega) (by omega) u hu v hvr
          · simp only [bs_tail, List.mem_flatten, List.mem_map, List.mem_range] at h2
            obtain ⟨_, ⟨r, hr, rfl⟩, hvr⟩ := h2
            exact haBlk0_lt_pos j.2 j.2 (by omega) (by omega) u hu v hvr
        have hlt_d_rest : ListLT d (aBlk j.1 0 ++ interact as_tail bs_tail) :=
          listLT_append_right.mpr ⟨hlt_d_b0, listLT_trans (haBlk_ne j.1 0) hlt_d_b0 hlt_b0_inter⟩
        have hlt_a0_rest : ListLT (aBlk i.1 0) (d ++ aBlk j.1 0 ++ interact as_tail bs_tail) := by
          rw [List.append_assoc]
          refine listLT_append_right.mpr ⟨hlt_a0_d, listLT_trans ?_ hlt_a0_d hlt_d_rest⟩
          rw [hd_eq]; exact nthBlock_ne_nil N _ (by omega)
        have hlt_c_rest : ListLT c (aBlk i.1 0 ++ (d ++ (aBlk j.1 0 ++ interact as_tail bs_tail))) :=
          listLT_append_right.mpr ⟨hlt_c_a0,
            listLT_trans (haBlk_ne i.1 0) hlt_c_a0 (by simpa [List.append_assoc] using hlt_a0_rest)⟩
        refine ⟨hpw_c, ⟨haBlk_pw i.1 0, ⟨hpw_d, ⟨haBlk_pw j.1 0, hpw_inter, hlt_b0_inter⟩,
          hlt_d_rest⟩, by simpa [List.append_assoc] using hlt_a0_rest⟩, hlt_c_rest⟩
      have hfb : FormBody (kaOfForm l) (kbOfForm l) (x i) (x j) zs := by
        refine ⟨hlen_lt, aBlk i.1 0, as_tail, aBlk j.1 0, bs_tail, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hpw_zs⟩
        · dsimp only [x]; rw [← has_eq]
        · dsimp only [x]; rw [← hbs_eq]
        · intro u hu; rw [← has_eq] at hu
          simp only [as_full, List.mem_map, List.mem_range] at hu
          obtain ⟨r, _, rfl⟩ := hu; exact haBlk_ne i.1 r
        · intro v hv; rw [← hbs_eq] at hv
          simp only [bs_full, List.mem_map, List.mem_range] at hv
          obtain ⟨r, _, rfl⟩ := hv; exact haBlk_ne j.1 r
        · rw [← has_eq, heven]; simp [as_full]
        · rw [← hbs_eq]; simp [bs_full, k]
      have hfp : FormPair l (x i) (x j) := ⟨hl, zs, hfb⟩
      refine ⟨hfp, ?_⟩
      rw [interScheme_eq_of_formBody hl hfb]
      intro z hz
      dsimp only [zs] at hz
      simp only [List.mem_append, mem_interact_iff] at hz
      rcases hz with (((h | h) | h) | h) | (h | h)
      · rw [hc_eq] at h; exact nthBlock_mem hN _ _ z h
      · exact haBlk_mem i.1 0 z h
      · rw [hd_eq] at h; exact nthBlock_mem hN _ _ z h
      · exact haBlk_mem j.1 0 z h
      · simp only [as_tail, List.mem_flatten, List.mem_map, List.mem_range] at h
        obtain ⟨_, ⟨r, _, rfl⟩, hzr⟩ := h; exact haBlk_mem i.1 (r + 1) z hzr
      · simp only [bs_tail, List.mem_flatten, List.mem_map, List.mem_range] at h
        obtain ⟨_, ⟨r, _, rfl⟩, hzr⟩ := h; exact haBlk_mem j.1 (r + 1) z hzr
  · -- Even form `l = 2k`: `kaOfForm l = k + 1`, `kbOfForm l = k`.
    have hka_eq : kaOfForm l = k + 1 := by
      have h1 := kbOfForm_le_kaOfForm l
      have h2 := kaOfForm_le_kbOfForm_succ l
      omega
    let x : Fin m → List ℕ := fun i => ((List.range (k + 1)).map (fun r => aBlk i.1 r)).flatten
    refine ⟨x, ?_, ?_⟩
    · intro i
      have hpw_range : ∀ t, t ≤ k + 1 → (((List.range t).map (fun r => aBlk i.1 r)).flatten).Pairwise (· < ·) := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          rw [List.range_succ, List.map_append, List.flatten_append, pairwise_lt_append]
          refine ⟨ih (by omega), by simpa using haBlk_pw i.1 t, ?_⟩
          intro u hu v hv
          simp only [List.mem_flatten, List.mem_map, List.mem_range] at hu
          obtain ⟨w, ⟨r, hr, rfl⟩, hur⟩ := hu
          simp only [List.map_singleton, List.flatten_singleton] at hv
          cases r with
          | zero => exact haBlk0_lt_pos i.2 i.2 (by omega) (by omega) u hur v hv
          | succ r' =>
            apply haBlk_lt_of_idx i.2 (by omega) (by omega) i.2 (by omega) (by omega) _ u hur v hv
            dsimp only [idxOf]
            have hne1 : r' + 1 ≠ k := by omega
            simp only [hne1, ↓reduceIte]
            split_ifs
            · have : (r' + 1 - 1) * m + i.1 < (r' + 1) * m := by
                have hmul : (r' + 1) * m = r' * m + m := by rw [Nat.add_mul, Nat.one_mul]
                simp only [Nat.add_sub_cancel]; omega
              have hle : (r' + 1) * m ≤ (t - 1) * m := Nat.mul_le_mul_right m (by omega)
              omega
            · have : (r' + 1 - 1) * m + i.1 < (r' + 1) * m := by
                have hmul : (r' + 1) * m = r' * m + m := by rw [Nat.add_mul, Nat.one_mul]
                simp only [Nat.add_sub_cancel]; omega
              have hle : (r' + 1) * m ≤ (t - 1) * m := Nat.mul_le_mul_right m (by omega)
              omega
      exact hpw_range (k + 1) le_rfl
    · intro i j hij
      let as_full := (List.range (k + 1)).map (fun r => aBlk i.1 r)
      let as_tail := (List.range k).map (fun r => aBlk i.1 (r + 1))
      have has_eq : as_full = aBlk i.1 0 :: as_tail := by
        dsimp only [as_full, as_tail]
        rw [List.range_succ_eq_map]
        simp [List.map_map]
      -- For `y = x j`, coalesce the last two blocks `aBlk j (k - 1)` and `aBlk j k` into ONE block!
      let bLast := aBlk j.1 (k - 1) ++ aBlk j.1 k
      let b0 := if k = 1 then bLast else aBlk j.1 0
      let bs_tail : List (List ℕ) :=
        if k = 1 then []
        else ((List.range (k - 2)).map (fun r => aBlk j.1 (r + 1))) ++ [bLast]
      have hbs_flat : (b0 :: bs_tail).flatten = x j := by
        dsimp only [x, b0, bs_tail, bLast]
        by_cases hk1 : k = 1
        · simp only [hk1, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil]
          simp [List.range_succ]
        · simp only [hk1, ↓reduceIte, List.flatten_cons, List.flatten_append]
          have h1 : k + 1 = (k - 1) + 2 := by omega
          have h2 : k - 1 = (k - 2) + 1 := by omega
          conv_rhs =>
            rw [h1, List.range_succ, List.range_succ, List.map_append, List.map_append,
              List.flatten_append, List.flatten_append]
          simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
          have hhead : ((List.range (k - 1)).map (fun r => aBlk j.1 r)).flatten =
              aBlk j.1 0 ++ ((List.range (k - 2)).map (fun r => aBlk j.1 (r + 1))).flatten := by
            conv_lhs => rw [h2, List.range_succ_eq_map]
            simp [List.map_map, Function.comp_def]
          rw [hhead, List.append_assoc]
          have hsub2 : k - 1 + 1 = k := by omega
          rw [hsub2]
          simp only [List.flatten_nil, List.append_nil]
      have hbs_len : (b0 :: bs_tail).length = k := by
        dsimp only [bs_tail]
        split_ifs with hk1
        · simp [hk1]
        · simp; omega
      have hc_eq : accLengths 0 (aBlk i.1 0 :: as_tail) = nthBlock N (s1Cursor i.1) (k + 1) := by
        rw [← has_eq]; exact hacc_aBlk i.1 (k + 1)
      -- `d = accLengths 0 (b0 :: bs_tail)` equals `(nthBlock N (s1Cursor j) (k - 1)) ++ [dVal j k]`!
      have hd_eq : accLengths 0 (b0 :: bs_tail) =
          nthBlock N (s1Cursor j.1) (k - 1) ++ [dVal j.1 k] := by
        have hlt_dk : dVal j.1 (k - 1) < dVal j.1 k := he_mono (by omega)
        by_cases hk1 : k = 1
        · simp only [b0, bs_tail, hk1, ↓reduceIte, accLengths, bLast, List.length_append, haBlk_len,
            nthBlock, Nat.sub_self, List.range_zero, List.map_nil, List.nil_append, List.cons.injEq,
            and_true]
          have hlt01 : dVal j.1 0 < dVal j.1 1 := he_mono (by omega)
          simp only [blkLen, Nat.zero_add]; omega
        · simp only [b0, bs_tail, hk1, ↓reduceIte]
          have hacc_app : ∀ (acc : ℕ) (ls₁ ls₂ : List (List ℕ)),
              accLengths acc (ls₁ ++ ls₂) =
                accLengths acc ls₁ ++ accLengths (acc + ls₁.flatten.length) ls₂ := by
            intro acc ls₁ ls₂
            induction ls₁ generalizing acc with
            | nil => simp [accLengths]
            | cons u us ihu =>
              simp only [List.cons_append, accLengths, List.flatten_cons, List.length_append, ihu,
                Nat.add_assoc]
          have hpre : aBlk j.1 0 :: (List.range (k - 2)).map (fun r => aBlk j.1 (r + 1)) =
              (List.range (k - 1)).map (fun r => aBlk j.1 r) := by
            have h2 : k - 1 = (k - 2) + 1 := by omega
            conv_rhs => rw [h2, List.range_succ_eq_map]
            simp [List.map_map]
          have hsplit : aBlk j.1 0 :: ((List.range (k - 2)).map (fun r => aBlk j.1 (r + 1)) ++ [bLast]) =
              (aBlk j.1 0 :: (List.range (k - 2)).map (fun r => aBlk j.1 (r + 1))) ++ [bLast] := rfl
          rw [hsplit, hpre, hacc_app, hacc_aBlk j.1 (k - 1), Nat.zero_add]
          -- Compute `((List.range (k - 1)).map (aBlk j.1)).flatten.length = dVal j.1 (k - 2)`.
          have hpre_len : ((List.range (k - 1)).map (fun r => aBlk j.1 r)).flatten.length =
              dVal j.1 (k - 2) := by
            have hlast := accLengths_getLast 0 (aBlk j.1 0)
              ((List.range (k - 2)).map (fun r => aBlk j.1 (r + 1)))
            simp only [Nat.zero_add] at hlast
            have hacc' : accLengths 0 (aBlk j.1 0 :: (List.range (k - 2)).map (fun r => aBlk j.1 (r + 1))) =
                nthBlock N (s1Cursor j.1) (k - 1) := by
              rw [hpre]; exact hacc_aBlk j.1 (k - 1)
            have hget : (accLengths 0 (aBlk j.1 0 :: (List.range (k - 2)).map (fun r => aBlk j.1 (r + 1)))).getLast? =
                (nthBlock N (s1Cursor j.1) (k - 1)).getLast? := congrArg List.getLast? hacc'
            rw [List.getLast?_eq_some_getLast (by simp [accLengths]),
              List.getLast?_eq_some_getLast (nthBlock_ne_nil N _ (by omega)), Option.some.injEq] at hget
            rw [← hpre, ← hlast, hget]
            simp only [nthBlock]
            rw [List.getLast_eq_getElem]
            simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, dVal, e]
            congr 1
          rw [hpre_len]
          simp only [accLengths, bLast, List.length_append, haBlk_len, List.append_cancel_left_eq,
            List.cons.injEq, and_true]
          have hk_sub : k - 1 = (k - 2) + 1 := by omega
          have hlt1 : dVal j.1 (k - 2) < dVal j.1 (k - 1) := he_mono (by omega)
          have h1 : blkLen j.1 (k - 1) = dVal j.1 (k - 1) - dVal j.1 (k - 2) := by
            conv_lhs => rw [hk_sub]
            simp only [blkLen]
            rw [← hk_sub]
          have h2 : blkLen j.1 k = dVal j.1 k - dVal j.1 (k - 1) := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq]
            simp only [blkLen]
            rw [← hk_eq]
          rw [h1, h2]; omega
      let c := accLengths 0 (aBlk i.1 0 :: as_tail)
      let d := accLengths 0 (b0 :: bs_tail)
      let zs := c ++ aBlk i.1 0 ++ d ++ b0 ++ interact as_tail bs_tail
      have hlen_lt : (x i).length < (x j).length := by
        have hi_len : (x i).length = dVal i.1 k := by
          have hlast := accLengths_getLast 0 (aBlk i.1 0) as_tail
          simp only [Nat.zero_add] at hlast
          have h1 : (x i).length = (aBlk i.1 0 :: as_tail).flatten.length := by
            dsimp only [x]; rw [← has_eq]
          have hget := congrArg List.getLast? hc_eq
          rw [List.getLast?_eq_some_getLast (by simp [accLengths]),
            List.getLast?_eq_some_getLast (nthBlock_ne_nil N _ (by omega)), Option.some.injEq] at hget
          rw [h1, ← hlast, hget]
          simp only [nthBlock]
          rw [List.getLast_eq_getElem]
          simp [dVal, e]
        have hj_len : (x j).length = dVal j.1 k := by
          have hlast := accLengths_getLast 0 b0 bs_tail
          simp only [Nat.zero_add] at hlast
          have hget := congrArg List.getLast? hd_eq
          rw [List.getLast?_eq_some_getLast (by simp [accLengths]),
            List.getLast?_eq_some_getLast (List.append_ne_nil_of_right_ne_nil _ (by simp)),
            Option.some.injEq] at hget
          rw [← hbs_flat, ← hlast, hget, List.getLast_append_singleton]
        rw [hi_len, hj_len]
        apply he_mono
        have h1 : s1Cursor i.1 + (k + 1) ≤ s1Cursor (i.1 + 1) := by rw [hs1_step]; omega
        have h2 : s1Cursor (i.1 + 1) ≤ s1Cursor j.1 := hs1_mono (by omega : i.1 + 1 ≤ j.1)
        omega
      have hpw_bLast : bLast.Pairwise (· < ·) := by
        dsimp only [bLast]
        rw [pairwise_lt_append]
        refine ⟨haBlk_pw j.1 (k - 1), haBlk_pw j.1 k, ?_⟩
        by_cases hk1 : k = 1
        · rw [hk1]; exact haBlk0_lt_pos j.2 j.2 le_rfl (by omega)
        · apply haBlk_lt_of_idx j.2 (by omega) (by omega) j.2 (by omega) le_rfl
          dsimp only [idxOf]
          have hne : k - 1 ≠ k := by omega
          simp only [hne, ↓reduceIte]
          have hmul : (k - 1) * m = (k - 2) * m + m := by
            have : k - 1 = (k - 2) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          have hsub : k - 1 - 1 = k - 2 := by omega
          rw [hsub, hmul]
          have : j.1 < m := j.2
          omega
      have hpw_b0 : b0.Pairwise (· < ·) := by
        dsimp only [b0]; split_ifs
        · exact hpw_bLast
        · exact haBlk_pw j.1 0
      have hb0_ne : b0 ≠ [] := by
        dsimp only [b0]; split_ifs
        · exact List.append_ne_nil_of_left_ne_nil (haBlk_ne j.1 (k - 1)) _
        · exact haBlk_ne j.1 0
      have hpw_d : d.Pairwise (· < ·) := by
        dsimp only [d]; rw [hd_eq, pairwise_lt_append]
        refine ⟨nthBlock_pairwise hN _ _, by simp, fun u hu v hv => ?_⟩
        simp only [List.mem_singleton] at hv; subst hv
        simp only [nthBlock, List.mem_map, List.mem_range] at hu
        obtain ⟨t, ht, rfl⟩ := hu
        exact he_mono (by omega : s1Cursor j.1 + t < s1Cursor j.1 + k)
      have hlt_a0_d : ListLT (aBlk i.1 0) d := by
        dsimp only [d]; rw [hd_eq, listLT_append_right]
        have hnot : ¬ (i.1 < m ∧ 1 ≤ 0 ∧ 0 ≤ k) := by omega
        have h1 : s1Cursor i.1 + (k + 1) + blkLen i.1 0 = s1Cursor (i.1 + 1) := by
          rw [hs1_step]; rfl
        refine ⟨?_, ?_⟩
        · apply nthBlock_listLT hN
          simp only [aStart, hnot, ↓reduceDIte, h1]
          exact hs1_mono (by omega : i.1 + 1 ≤ j.1)
        · intro u hu v hv
          simp only [List.mem_singleton] at hv; subst hv
          simp only [aBlk, aStart, hnot, ↓reduceDIte, nthBlock, List.mem_map, List.mem_range] at hu
          obtain ⟨t, ht, rfl⟩ := hu
          apply he_mono
          have h2 : s1Cursor (i.1 + 1) ≤ s1Cursor j.1 := hs1_mono (by omega : i.1 + 1 ≤ j.1)
          omega
      have hlt_d_b0 : ListLT d b0 := by
        dsimp only [d, b0]
        rw [hd_eq, listLT_append_left]
        have hlt_d_a0j : ListLT (nthBlock N (s1Cursor j.1) (k - 1)) (aBlk j.1 0) ∧
            ListLT [dVal j.1 k] (aBlk j.1 0) := by
          have hnot : ¬ (j.1 < m ∧ 1 ≤ 0 ∧ 0 ≤ k) := by omega
          refine ⟨?_, ?_⟩
          · apply nthBlock_listLT hN
            simp only [aStart, hnot, ↓reduceDIte]; omega
          · intro u hu v hv
            simp only [List.mem_singleton] at hu; subst hu
            simp only [aBlk, aStart, hnot, ↓reduceDIte, nthBlock, List.mem_map, List.mem_range] at hv
            obtain ⟨t, _, rfl⟩ := hv
            exact he_mono (by omega)
        split_ifs with hk1
        · simp only [bLast, hk1, Nat.sub_self, listLT_append_right]
          have ha0_lt_a1 : ListLT (aBlk j.1 0) (aBlk j.1 1) := haBlk0_lt_pos j.2 j.2 le_rfl (by omega)
          rw [hk1] at hlt_d_a0j
          exact ⟨⟨hlt_d_a0j.1, listLT_trans (haBlk_ne j.1 0) hlt_d_a0j.1 ha0_lt_a1⟩,
            ⟨hlt_d_a0j.2, listLT_trans (haBlk_ne j.1 0) hlt_d_a0j.2 ha0_lt_a1⟩⟩
        · exact hlt_d_a0j
      have hpw_inter : (interact as_tail bs_tail).Pairwise (· < ·) := by
        by_cases hk1 : k = 1
        · simp only [bs_tail, hk1, ↓reduceIte, interact_nil_right, as_tail]
          simpa using haBlk_pw i.1 1
        · simp only [bs_tail, hk1, ↓reduceIte]
          apply pairwise_lt_interact
          · simp [as_tail]; omega
          · simp [as_tail]; omega
          · intro u hu; simp only [as_tail, List.mem_map, List.mem_range] at hu
            obtain ⟨r, _, rfl⟩ := hu; exact haBlk_pw i.1 (r + 1)
          · intro v hv
            simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hv
            rcases hv with ⟨r, _, rfl⟩ | rfl
            · exact haBlk_pw j.1 (r + 1)
            · exact hpw_bLast
          · intro u hu; simp only [as_tail, List.mem_map, List.mem_range] at hu
            obtain ⟨r, _, rfl⟩ := hu; exact haBlk_ne i.1 (r + 1)
          · intro v hv
            simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hv
            rcases hv with ⟨r, _, rfl⟩ | rfl
            · exact haBlk_ne j.1 (r + 1)
            · exact List.append_ne_nil_of_left_ne_nil (haBlk_ne j.1 (k - 1)) _
          · intro r hr_x hr_y
            simp only [as_tail, List.length_map, List.length_range] at hr_x
            simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hr_y
            simp only [as_tail, List.getElem_map, List.getElem_range]
            by_cases hrlast : r < k - 2
            · rw [List.getElem_append_left (by simp [hrlast])]
              simp only [List.getElem_map, List.getElem_range]
              apply haBlk_lt_of_idx i.2 (by omega) (by omega) j.2 (by omega) (by omega)
              dsimp only [idxOf]
              have hne : r + 1 ≠ k := by omega
              simp only [hne, ↓reduceIte]
              have : i.1 < j.1 := hij
              omega
            · have hr_eq : r = k - 2 := by omega
              rw [List.getElem_append_right (by simp; omega)]
              have hidx0 : r - ((List.range (k - 2)).map (fun r => aBlk j.1 (r + 1))).length = 0 := by
                simp; omega
              simp only [hidx0, List.getElem_singleton]
              dsimp only [bLast]
              rw [listLT_append_right]
              have hr1 : r + 1 = k - 1 := by omega
              rw [hr1]
              refine ⟨?_, ?_⟩
              · apply haBlk_lt_of_idx i.2 (by omega) (by omega) j.2 (by omega) (by omega)
                dsimp only [idxOf]
                have hne : k - 1 ≠ k := by omega
                simp only [hne, ↓reduceIte]
                have : i.1 < j.1 := hij
                omega
              · apply haBlk_lt_of_idx i.2 (by omega) (by omega) j.2 (by omega) le_rfl
                dsimp only [idxOf]
                have hne : k - 1 ≠ k := by omega
                simp only [hne, ↓reduceIte]
                have hmul : (k - 1) * m = (k - 2) * m + m := by
                  have : k - 1 = (k - 2) + 1 := by omega
                  rw [this, Nat.add_mul, Nat.one_mul]
                have hsub : k - 1 - 1 = k - 2 := by omega
                rw [hsub, hmul]
                have : i.1 < m := i.2
                omega
          · intro r hr_y hr_x
            simp only [as_tail, List.length_map, List.length_range] at hr_x
            simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hr_y
            simp only [as_tail, List.getElem_map, List.getElem_range]
            by_cases hrlast : r < k - 2
            · rw [List.getElem_append_left (by simp [hrlast])]
              simp only [List.getElem_map, List.getElem_range]
              apply haBlk_lt_of_idx j.2 (by omega) (by omega) i.2 (by omega) (by omega)
              dsimp only [idxOf]
              have hne1 : r + 1 ≠ k := by omega
              have hne2 : r + 1 + 1 ≠ k := by omega
              simp only [hne1, hne2, ↓reduceIte]
              have hmul : (r + 1) * m = r * m + m := by rw [Nat.add_mul, Nat.one_mul]
              simp only [Nat.add_sub_cancel]
              have : j.1 < m := j.2
              omega
            · have hr_eq : r = k - 2 := by omega
              rw [List.getElem_append_right (by simp; omega)]
              have hidx0 : r - ((List.range (k - 2)).map (fun r => aBlk j.1 (r + 1))).length = 0 := by
                simp; omega
              simp only [hidx0, List.getElem_singleton]
              have hr2 : r + 1 + 1 = k := by omega
              rw [hr2]
              dsimp only [bLast]
              rw [listLT_append_left]
              refine ⟨?_, ?_⟩
              · apply haBlk_lt_of_idx j.2 (by omega) (by omega) i.2 (by omega) le_rfl
                dsimp only [idxOf]
                have hne : k - 1 ≠ k := by omega
                simp only [hne, ↓reduceIte]
                have hmul : (k - 1) * m = (k - 2) * m + m := by
                  have : k - 1 = (k - 2) + 1 := by omega
                  rw [this, Nat.add_mul, Nat.one_mul]
                have hsub : k - 1 - 1 = k - 2 := by omega
                rw [hsub, hmul]
                have : j.1 < m := j.2
                omega
              · -- THE REVERSAL! `j > i` implies `idxOf j k < idxOf i k`!
                apply haBlk_lt_of_idx j.2 (by omega) le_rfl i.2 (by omega) le_rfl
                dsimp only [idxOf]
                simp only [↓reduceIte]
                have : i.1 < j.1 := hij
                have : j.1 < m := j.2
                omega
      have hlt_b0_inter : ListLT b0 (interact as_tail bs_tail) := by
        by_cases hk1 : k = 1
        · simp only [b0, bs_tail, hk1, ↓reduceIte, interact_nil_right, as_tail, List.range_one,
            List.map_singleton, List.flatten_singleton, bLast, Nat.sub_self, listLT_append_left]
          refine ⟨haBlk0_lt_pos j.2 i.2 le_rfl (by omega), ?_⟩
          apply haBlk_lt_of_idx j.2 le_rfl (by omega) i.2 le_rfl (by omega)
          dsimp only [idxOf]; simp only [hk1, ↓reduceIte]
          have : i.1 < j.1 := hij
          have : j.1 < m := j.2
          omega
        · simp only [b0, bs_tail, hk1, ↓reduceIte]
          intro u hu v hv
          rw [mem_interact_iff] at hv
          rcases hv with h1 | h2
          · simp only [as_tail, List.mem_flatten, List.mem_map, List.mem_range] at h1
            obtain ⟨_, ⟨r, hr, rfl⟩, hvr⟩ := h1
            exact haBlk0_lt_pos j.2 i.2 (by omega) (by omega) u hu v hvr
          · simp only [List.mem_flatten, List.mem_append, List.mem_map, List.mem_range,
              List.mem_singleton] at h2
            obtain ⟨_, ⟨r, hr, rfl⟩ | rfl, hvr⟩ := h2
            · exact haBlk0_lt_pos j.2 j.2 (by omega) (by omega) u hu v hvr
            · rcases List.mem_append.mp hvr with hvr1 | hvr2
              · exact haBlk0_lt_pos j.2 j.2 (by omega) (by omega) u hu v hvr1
              · exact haBlk0_lt_pos j.2 j.2 (by omega) le_rfl u hu v hvr2
      have hpw_zs : zs.Pairwise (· < ·) := by
        dsimp only [zs]
        simp only [List.append_assoc, pairwise_lt_append]
        have hpw_c : c.Pairwise (· < ·) := by
          dsimp only [c]; rw [hc_eq]; exact nthBlock_pairwise hN _ _
        have hlt_c_a0 : ListLT c (aBlk i.1 0) := by
          dsimp only [c]; rw [hc_eq]; apply nthBlock_listLT hN
          have hnot : ¬ (i.1 < m ∧ 1 ≤ 0 ∧ 0 ≤ k) := by omega
          simp only [aStart, hnot, ↓reduceDIte]; omega
        have hlt_d_rest : ListLT d (b0 ++ interact as_tail bs_tail) :=
          listLT_append_right.mpr ⟨hlt_d_b0, listLT_trans hb0_ne hlt_d_b0 hlt_b0_inter⟩
        have hd_ne : d ≠ [] := by
          dsimp only [d]; rw [hd_eq]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)
        have hlt_a0_rest : ListLT (aBlk i.1 0) (d ++ (b0 ++ interact as_tail bs_tail)) :=
          listLT_append_right.mpr ⟨hlt_a0_d, listLT_trans hd_ne hlt_a0_d hlt_d_rest⟩
        have hlt_c_rest : ListLT c (aBlk i.1 0 ++ (d ++ (b0 ++ interact as_tail bs_tail))) :=
          listLT_append_right.mpr ⟨hlt_c_a0, listLT_trans (haBlk_ne i.1 0) hlt_c_a0 hlt_a0_rest⟩
        exact ⟨hpw_c, ⟨haBlk_pw i.1 0, ⟨hpw_d, ⟨hpw_b0, hpw_inter, hlt_b0_inter⟩, hlt_d_rest⟩,
          hlt_a0_rest⟩, hlt_c_rest⟩
      have hfb : FormBody (kaOfForm l) (kbOfForm l) (x i) (x j) zs := by
        refine ⟨hlen_lt, aBlk i.1 0, as_tail, b0, bs_tail, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hpw_zs⟩
        · dsimp only [x]; rw [← has_eq]
        · exact hbs_flat.symm
        · intro u hu; rw [← has_eq] at hu
          simp only [as_full, List.mem_map, List.mem_range] at hu
          obtain ⟨r, _, rfl⟩ := hu; exact haBlk_ne i.1 r
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hb0_ne
          · dsimp only [bs_tail] at hv'
            split_ifs at hv'
            · simp at hv'
            · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hv'
              rcases hv' with ⟨r, _, rfl⟩ | rfl
              · exact haBlk_ne j.1 (r + 1)
              · exact List.append_ne_nil_of_left_ne_nil (haBlk_ne j.1 (k - 1)) _
        · rw [← has_eq, hka_eq]; simp [as_full]
        · exact hbs_len
      have hfp : FormPair l (x i) (x j) := ⟨hl, zs, hfb⟩
      refine ⟨hfp, ?_⟩
      rw [interScheme_eq_of_formBody hl hfb]
      intro z hz
      dsimp only [zs] at hz
      simp only [List.mem_append, mem_interact_iff] at hz
      rcases hz with (((h | h) | h) | h) | (h | h)
      · dsimp only [c] at h; rw [hc_eq] at h; exact nthBlock_mem hN _ _ z h
      · exact haBlk_mem i.1 0 z h
      · dsimp only [d] at h; rw [hd_eq] at h
        rcases List.mem_append.mp h with h1 | h2
        · exact nthBlock_mem hN _ _ z h1
        · simp only [List.mem_singleton] at h2; subst h2
          exact Nat.nth_mem_of_infinite hN _
      · dsimp only [b0] at h; split_ifs at h
        · rcases List.mem_append.mp h with h1 | h2
          · exact haBlk_mem j.1 (k - 1) z h1
          · exact haBlk_mem j.1 k z h2
        · exact haBlk_mem j.1 0 z h
      · simp only [as_tail, List.mem_flatten, List.mem_map, List.mem_range] at h
        obtain ⟨_, ⟨r, _, rfl⟩, hzr⟩ := h; exact haBlk_mem i.1 (r + 1) z hzr
      · dsimp only [bs_tail] at h; split_ifs at h
        · simp at h
        · simp only [List.mem_flatten, List.mem_append, List.mem_map, List.mem_range,
            List.mem_singleton] at h
          obtain ⟨_, ⟨r, _, rfl⟩ | rfl, hzr⟩ := h
          · exact haBlk_mem j.1 (r + 1) z hzr
          · rcases List.mem_append.mp hzr with h1 | h2
            · exact haBlk_mem j.1 (k - 1) z h1
            · exact haBlk_mem j.1 k z h2

/-! ### Paulson's `Merge` Predicate for Lemma 3.8 -/

/-- Paulson's inductive `merge` predicate: coalesces consecutive blocks of `as` and `bs`
into alternating blocks `us` and `vs` with `u_0 < v_0 < u_1 < v_1 < ...`. -/
inductive Merge : List (List ℕ) → List (List ℕ) → List (List ℕ) → List (List ℕ) → Prop
  | nil_nil : Merge [] [] [] []
  | nil_right {as : List (List ℕ)} : as ≠ [] → Merge as [] [as.flatten] []
  | step {as₁ as₂ bs₁ bs₂ us vs : List (List ℕ)} :
      as₁ ≠ [] → bs₁ ≠ [] →
      ListLT as₁.flatten bs₁.flatten →
      ListLT bs₁.flatten as₂.flatten →
      Merge as₂ bs₂ us vs →
      Merge (as₁ ++ as₂) (bs₁ ++ bs₂) (as₁.flatten :: us) (bs₁.flatten :: vs)

lemma merge_flatten {as bs us vs : List (List ℕ)} (h : Merge as bs us vs) :
    us.flatten = as.flatten ∧ vs.flatten = bs.flatten := by
  induction h with
  | nil_nil => exact ⟨rfl, rfl⟩
  | nil_right _ => simp
  | step _ _ _ _ _ ih =>
    simp [List.flatten_append, ih.1, ih.2]

lemma merge_lengths {as bs us vs : List (List ℕ)} (h : Merge as bs us vs) :
    vs.length ≤ us.length ∧ us.length ≤ vs.length + 1 ∧ us.length ≤ as.length ∧
    (bs ≠ [] → 1 ≤ vs.length) := by
  induction h with
  | nil_nil => simp
  | @nil_right as hne =>
    have hpos : 1 ≤ as.length := List.length_pos_of_ne_nil hne
    simp [hpos]
  | @step as₁ as₂ bs₁ bs₂ us vs has₁ hbs₁ _ _ _ ih =>
    have h1 : 1 ≤ as₁.length := List.length_pos_of_ne_nil has₁
    simp only [List.length_cons, List.length_append]
    refine ⟨by omega, by omega, by omega, fun _ => by omega⟩

lemma merge_nonempty {as bs us vs : List (List ℕ)} (h : Merge as bs us vs)
    (hnea : ∀ a ∈ as, a ≠ []) (hneb : ∀ b ∈ bs, b ≠ []) :
    (∀ u ∈ us, u ≠ []) ∧ (∀ v ∈ vs, v ≠ []) := by
  induction h with
  | nil_nil => simp
  | @nil_right as hne =>
    refine ⟨fun u hu => ?_, by simp⟩
    simp only [List.mem_singleton] at hu; subst hu
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil as hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a (hnea a ha)
    exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨a, ha, hx⟩)
  | @step as₁ as₂ bs₁ bs₂ us vs has₁ hbs₁ _ _ _ ih =>
    have ⟨ihu, ihv⟩ := ih
      (fun a ha => hnea a (List.mem_append_right _ ha))
      (fun b hb => hneb b (List.mem_append_right _ hb))
    refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil as₁ has₁
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a (hnea a (List.mem_append_left _ ha))
        exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨a, ha, hx⟩)
      · exact ihu u hu'
    · rcases List.mem_cons.mp hv with rfl | hv'
      · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil bs₁ hbs₁
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b (hneb b (List.mem_append_left _ hb))
        exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨b, hb, hx⟩)
      · exact ihv v hv'

lemma merge_pairwise_interact {as bs us vs : List (List ℕ)} (h : Merge as bs us vs)
    (hpwa : as.flatten.Pairwise (· < ·)) (hpwb : bs.flatten.Pairwise (· < ·))
    (hneb : ∀ b ∈ bs, b ≠ []) :
    (interact us vs).Pairwise (· < ·) := by
  induction h with
  | nil_nil => simp [interact]
  | nil_right _ => simpa [interact] using hpwa
  | @step as₁ as₂ bs₁ bs₂ us vs has₁ hbs₁ hlt1 hlt2 hrest ih =>
    rw [List.flatten_append, pairwise_lt_append] at hpwa hpwb
    have hpw_rest : (interact us vs).Pairwise (· < ·) :=
      ih hpwa.2.1 hpwb.2.1 (fun b hb => hneb b (List.mem_append_right _ hb))
    have ⟨hfu, hfv⟩ := merge_flatten hrest
    simp only [interact, List.append_assoc, pairwise_lt_append]
    have hlt_b1_rest : ListLT bs₁.flatten (interact us vs) := by
      intro x hx y hy
      rw [mem_interact_iff, hfu, hfv] at hy
      rcases hy with hy1 | hy2
      · exact hlt2 x hx y hy1
      · exact hpwb.2.2 x hx y hy2
    have hlt_a1_rest : ListLT as₁.flatten (bs₁.flatten ++ interact us vs) := by
      rw [listLT_append_right]
      refine ⟨hlt1, fun x hx y hy => ?_⟩
      rw [mem_interact_iff, hfu, hfv] at hy
      rcases hy with hy1 | hy2
      · exact hpwa.2.2 x hx y hy1
      · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil bs₁ hbs₁
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil b (hneb b (List.mem_append_left _ hb))
        have hwf : w ∈ bs₁.flatten := List.mem_flatten.mpr ⟨b, hb, hw⟩
        exact lt_trans (hlt1 x hx w hwf) (hpwb.2.2 w hwf y hy2)
    exact ⟨hpwa.1, ⟨hpwb.1, hpw_rest, hlt_b1_rest⟩, hlt_a1_rest⟩

/-- Every element of `accLengths acc us` belongs to `accLengths acc as`, and similarly for `bs`! -/
lemma accLengths_subset_of_merge {as bs us vs : List (List ℕ)} (h : Merge as bs us vs) :
    ∀ acc : ℕ,
      (∀ z ∈ accLengths acc us, z ∈ accLengths acc as) ∧
      (∀ z ∈ accLengths acc vs, z ∈ accLengths acc bs) := by
  have hacc_app : ∀ (acc : ℕ) (ls₁ ls₂ : List (List ℕ)),
      accLengths acc (ls₁ ++ ls₂) =
        accLengths acc ls₁ ++ accLengths (acc + ls₁.flatten.length) ls₂ := by
    intro acc ls₁ ls₂
    induction ls₁ generalizing acc with
    | nil => simp [accLengths]
    | cons u us ihu =>
      simp only [List.cons_append, accLengths, List.flatten_cons, List.length_append, ihu,
        Nat.add_assoc]
  have hlast_mem : ∀ (acc : ℕ) (ls : List (List ℕ)), ls ≠ [] →
      acc + ls.flatten.length ∈ accLengths acc ls := by
    intro acc ls hne
    cases ls with
    | nil => exact absurd rfl hne
    | cons l ls =>
      rw [← accLengths_getLast acc l ls]
      exact List.getLast_mem _
  induction h with
  | nil_nil => intro acc; simp [accLengths]
  | @nil_right as hne =>
    intro acc
    refine ⟨fun z hz => ?_, by simp [accLengths]⟩
    simp only [accLengths, List.mem_singleton] at hz
    subst hz
    exact hlast_mem acc as hne
  | @step as₁ as₂ bs₁ bs₂ us vs has₁ hbs₁ _ _ _ ih =>
    intro acc
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · simp only [accLengths, List.mem_cons] at hz
      rw [hacc_app]
      rcases hz with rfl | hz'
      · exact List.mem_append_left _ (hlast_mem acc as₁ has₁)
      · exact List.mem_append_right _ ((ih (acc + as₁.flatten.length)).1 z hz')
    · simp only [accLengths, List.mem_cons] at hz
      rw [hacc_app]
      rcases hz with rfl | hz'
      · exact List.mem_append_left _ (hlast_mem acc bs₁ hbs₁)
      · exact List.mem_append_right _ ((ih (acc + bs₁.flatten.length)).2 z hz')

private lemma mem_takeWhile_true {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    simp only [List.takeWhile_cons] at h
    split_ifs at h with hpa
    · rcases List.mem_cons.mp h with rfl | hx
      · exact hpa
      · exact mem_takeWhile_true p l hx
    · simp at h

private lemma dropWhile_eq_cons_false {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {x : α} {xs : List α}, l.dropWhile p = x :: xs → p x = false
  | [], _, _, h => by simp at h
  | a :: l, x, xs, h => by
    simp only [List.dropWhile_cons] at h
    split_ifs at h with hpa
    · exact dropWhile_eq_cons_false p l h
    · have hax : a = x := (List.cons.inj h).1
      subst hax
      exact Bool.eq_false_iff.mpr hpa

/-- **Existence of `Merge`** (`merge_exists` in Džamonja–Koutsoukou-Argyraki–Paulson 2021):
If `as, bs` are lists of nonempty strictly increasing blocks (with `bs ≠ [] → as ≠ []`),
`as.head < bs.head` when both are nonempty, and every pair `(a, b) ∈ as × bs` is comparable
(`ListLT a b ∨ ListLT b a`), then `∃ us vs, Merge as bs us vs` AND `us.head < bs.head`. -/
lemma merge_exists :
    ∀ n : ℕ, ∀ (as bs : List (List ℕ)),
      as.length + bs.length = n →
      (bs ≠ [] → as ≠ []) →
      as.flatten.Pairwise (· < ·) →
      bs.flatten.Pairwise (· < ·) →
      (∀ a ∈ as, a ≠ []) →
      (∀ b ∈ bs, b ≠ []) →
      (∀ a ∈ as, ∀ b ∈ bs, ListLT a b ∨ ListLT b a) →
      (∀ (ha : as ≠ []) (hb : bs ≠ []), ListLT (as.head ha) (bs.head hb)) →
      ∃ us vs, Merge as bs us vs ∧
        (∀ (hu : us ≠ []) (hb : bs ≠ []), ListLT (us.head hu) (bs.head hb)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro as bs hsum hne_imp hpwa hpwb hnea hneb hcomp hhead
    cases as with
    | nil =>
      cases bs with
      | nil => exact ⟨[], [], Merge.nil_nil, by simp⟩
      | cons b bs => exact absurd rfl (hne_imp (List.cons_ne_nil b bs))
    | cons a as' =>
      cases bs with
      | nil =>
        refine ⟨[(a :: as').flatten], [], Merge.nil_right (List.cons_ne_nil a as'), by simp⟩
      | cons b bs' =>
        -- Split `a :: as'` into `as₁ = takeWhile (fun u => ListLT u b)` and `as₂ = dropWhile ...`.
        let pA : List ℕ → Bool := fun u => decide (ListLT u b)
        let as₁ := (a :: as').takeWhile pA
        let as₂ := (a :: as').dropWhile pA
        have has_eq : as₁ ++ as₂ = a :: as' := List.takeWhile_append_dropWhile
        have has₁_ne : as₁ ≠ [] := by
          have ha_lt_b : ListLT a b := hhead (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          simp only [as₁, List.takeWhile_cons, pA, decide_eq_true ha_lt_b, ↓reduceIte]
          exact List.cons_ne_nil _ _
        have has₁_lt_b : ∀ u ∈ as₁, ListLT u b := fun u hu => by
          have := mem_takeWhile_true pA (a :: as') hu
          simpa [pA] using this
        have has₁_lt_bs : ListLT as₁.flatten (b :: bs').flatten := by
          intro x hx y hy
          rw [List.mem_flatten] at hx
          obtain ⟨u, hu, hxu⟩ := hx
          simp only [List.flatten_cons, List.mem_append] at hy
          rcases hy with hyb | hybs'
          · exact has₁_lt_b u hu x hxu y hyb
          · rw [List.flatten_cons, pairwise_lt_append] at hpwb
            exact listLT_trans (hneb b List.mem_cons_self) (has₁_lt_b u hu) hpwb.2.2 x hxu y hybs'
        cases has₂_eq : as₂ with
        | nil =>
          -- All of `a :: as'` is `< b`! Take `bs₁ = b :: bs'` and `bs₂ = []`!
          refine ⟨[(a :: as').flatten], [(b :: bs').flatten], ?_, ?_⟩
          · have hstep := Merge.step (as₁ := as₁) (as₂ := []) (bs₁ := b :: bs') (bs₂ := [])
              has₁_ne (List.cons_ne_nil _ _) has₁_lt_bs (listLT_nil_right _) Merge.nil_nil
            rw [has₂_eq, List.append_nil] at has_eq
            rw [has_eq, List.append_nil, List.append_nil] at hstep
            exact hstep
          · intro _ _
            simp only [List.head_cons]
            rw [has₂_eq, List.append_nil] at has_eq
            rw [← has_eq]
            intro x hx y hy
            rw [List.mem_flatten] at hx
            obtain ⟨u, hu, hxu⟩ := hx
            exact has₁_lt_b u hu x hxu y hy
        | cons a₂ as₂' =>
          -- `a₂` is the first block of `a :: as'` NOT `< b`, so by comparability `b < a₂`!
          have ha₂_mem : a₂ ∈ a :: as' := by
            rw [← has_eq, has₂_eq]; exact List.mem_append_right _ List.mem_cons_self
          have ha₂_not_lt : ¬ ListLT a₂ b := by
            have hfalse := dropWhile_eq_cons_false pA (a :: as') has₂_eq
            simpa [pA] using hfalse
          have hb_lt_a₂ : ListLT b a₂ :=
            (hcomp a₂ ha₂_mem b List.mem_cons_self).resolve_left ha₂_not_lt
          -- Now split `b :: bs'` into `bs₁ = takeWhile (fun v => ListLT v a₂)` and `bs₂ = dropWhile ...`.
          let pB : List ℕ → Bool := fun v => decide (ListLT v a₂)
          let bs₁ := (b :: bs').takeWhile pB
          let bs₂ := (b :: bs').dropWhile pB
          have hbs_eq : bs₁ ++ bs₂ = b :: bs' := List.takeWhile_append_dropWhile
          have hbs₁_ne : bs₁ ≠ [] := by
            simp only [bs₁, List.takeWhile_cons, pB, decide_eq_true hb_lt_a₂, ↓reduceIte]
            exact List.cons_ne_nil _ _
          have hbs₁_lt_a₂ : ∀ v ∈ bs₁, ListLT v a₂ := fun v hv => by
            have := mem_takeWhile_true pB (b :: bs') hv
            simpa [pB] using this
          have has₁_lt_bs₁ : ListLT as₁.flatten bs₁.flatten := by
            intro x hx y hy
            exact has₁_lt_bs x hx y (by
              rw [← hbs_eq, List.flatten_append]; exact List.mem_append_left _ hy)
          have hbs₁_lt_as₂ : ListLT bs₁.flatten (a₂ :: as₂').flatten := by
            intro x hx y hy
            rw [List.mem_flatten] at hx
            obtain ⟨v, hv, hxv⟩ := hx
            simp only [List.flatten_cons, List.mem_append] at hy
            rcases hy with hya₂ | hyas₂'
            · exact hbs₁_lt_a₂ v hv x hxv y hya₂
            · have hpwa₂ : (a₂ :: as₂').flatten.Pairwise (· < ·) := by
                rw [← has_eq, has₂_eq, List.flatten_append, pairwise_lt_append] at hpwa
                exact hpwa.2.1
              rw [List.flatten_cons, pairwise_lt_append] at hpwa₂
              exact listLT_trans (hnea a₂ ha₂_mem) (hbs₁_lt_a₂ v hv) hpwa₂.2.2 x hxv y hyas₂'
          have hpwa₂ : (a₂ :: as₂').flatten.Pairwise (· < ·) := by
            rw [← has_eq, has₂_eq, List.flatten_append, pairwise_lt_append] at hpwa
            exact hpwa.2.1
          have hpwb₂ : bs₂.flatten.Pairwise (· < ·) := by
            rw [← hbs_eq, List.flatten_append, pairwise_lt_append] at hpwb
            exact hpwb.2.1
          have hhead₂ : ∀ (ha : a₂ :: as₂' ≠ []) (hb : bs₂ ≠ []),
              ListLT ((a₂ :: as₂').head ha) (bs₂.head hb) := by
            intro _ hb
            revert hb
            cases hbs₂_eq : bs₂ with
            | nil => intro hb; exact absurd rfl hb
            | cons b₂ bs₂' =>
              intro _
              have hb₂_mem : b₂ ∈ b :: bs' := by
                rw [← hbs_eq, hbs₂_eq]; exact List.mem_append_right _ List.mem_cons_self
              have hb₂_not_lt : ¬ ListLT b₂ a₂ := by
                have hfalse := dropWhile_eq_cons_false pB (b :: bs') hbs₂_eq
                simpa [pB] using hfalse
              exact (hcomp a₂ ha₂_mem b₂ hb₂_mem).resolve_right hb₂_not_lt
          have hlt_len : (a₂ :: as₂').length + bs₂.length < n := by
            have h1 := congrArg List.length has_eq
            have h2 := congrArg List.length hbs_eq
            rw [has₂_eq, List.length_append] at h1
            rw [List.length_append] at h2
            have hp1 : 0 < as₁.length := List.length_pos_of_ne_nil has₁_ne
            have hp2 : 0 < bs₁.length := List.length_pos_of_ne_nil hbs₁_ne
            omega
          obtain ⟨us, vs, hmerge, _⟩ := ih ((a₂ :: as₂').length + bs₂.length) hlt_len
            (a₂ :: as₂') bs₂ rfl (fun _ => List.cons_ne_nil _ _) hpwa₂ hpwb₂
            (fun u hu => hnea u (by rw [← has_eq, has₂_eq]; exact List.mem_append_right _ hu))
            (fun v hv => hneb v (by rw [← hbs_eq]; exact List.mem_append_right _ hv))
            (fun u hu v hv => hcomp u (by rw [← has_eq, has₂_eq]; exact List.mem_append_right _ hu)
              v (by rw [← hbs_eq]; exact List.mem_append_right _ hv))
            hhead₂
          refine ⟨as₁.flatten :: us, bs₁.flatten :: vs, ?_, ?_⟩
          · rw [← has_eq, has₂_eq, ← hbs_eq]
            exact Merge.step has₁_ne hbs₁_ne has₁_lt_bs₁ hbs₁_lt_as₂ hmerge
          · intro _ _ x hx y hy
            simp only [List.head_cons] at hx hy
            rw [List.mem_flatten] at hx
            obtain ⟨u, hu, hxu⟩ := hx
            exact has₁_lt_b u hu x hxu y hy

end Erdos590Larson
