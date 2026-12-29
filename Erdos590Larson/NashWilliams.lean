module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# The Nash–Williams Partition Theorem

We prove the 2-color Nash–Williams partition theorem for thin families of finite subsets
of `ℕ`, following Todorčević's combinatorial forcing proof (Galvin–Prikry method).
-/

namespace Erdos590Larson

open Set
open scoped Classical

/-- Every element of `s` is strictly less than every element of `t`. -/
def FinsetLT (s t : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, x < y

/-- `s` is an initial segment of `t` (as increasing subsets of `ℕ`):
`s ⊆ t` and every element of `s` is strictly less than every element of `t \ s`. -/
def InitSeg (s t : Finset ℕ) : Prop :=
  s ⊆ t ∧ ∀ x ∈ s, ∀ y ∈ t, y ∉ s → x < y

lemma initSeg_refl (s : Finset ℕ) : InitSeg s s :=
  ⟨Finset.Subset.rfl, fun _ _ _ _ h => absurd ‹_› h⟩

lemma initSeg_empty (s : Finset ℕ) : InitSeg ∅ s :=
  ⟨Finset.empty_subset s, fun _ hx => by simp at hx⟩

lemma initSeg_trans {s t u : Finset ℕ} (hst : InitSeg s t) (htu : InitSeg t u) :
    InitSeg s u := by
  refine ⟨hst.1.trans htu.1, fun x hx y hy hys => ?_⟩
  by_cases hyt : y ∈ t
  · exact hst.2 x hx y hyt hys
  · exact htu.2 x (hst.1 hx) y hy hyt

lemma initSeg_antisymm {s t : Finset ℕ} (hst : InitSeg s t) (hts : InitSeg t s) :
    s = t :=
  Finset.Subset.antisymm hst.1 hts.1

lemma initSeg_subset {s t : Finset ℕ} (h : InitSeg s t) : s ⊆ t := h.1

lemma initSeg_insert_of_gt {s t : Finset ℕ} {n : ℕ}
    (hst : InitSeg s t) (hn_mem : n ∈ t) (hn_gt : ∀ x ∈ s, x < n)
    (hn_min : ∀ y ∈ t, y ∉ s → n ≤ y) :
    InitSeg (insert n s) t := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨hn_mem, hst.1⟩, fun x hx y hy hyn => ?_⟩
  have hys : y ∉ s := fun h => hyn (Finset.mem_insert_of_mem h)
  have hyn' : y ≠ n := fun h => hyn (h ▸ Finset.mem_insert_self n s)
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact lt_of_le_of_ne (hn_min y hy hys) hyn'.symm
  · exact hst.2 x hxs y hy hys

/-- Upper bound strictly above all elements of `s` (`0` if `s = ∅`, else `s.max' + 1`). -/
def strictBound (s : Finset ℕ) : ℕ :=
  s.sup (· + 1)

lemma lt_strictBound {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x < strictBound s := by
  have h : x + 1 ≤ s.sup (· + 1) := Finset.le_sup (f := (· + 1)) hx
  exact Nat.lt_of_succ_le h

lemma strictBound_mono {s t : Finset ℕ} (h : s ⊆ t) : strictBound s ≤ strictBound t :=
  Finset.sup_mono h

lemma strictBound_empty : strictBound ∅ = 0 := rfl

/-- A family `ℱ` of finite subsets of `ℕ` is thin (Nash–Williams) if no element is a
proper initial segment of another. -/
def Thin (ℱ : Set (Finset ℕ)) : Prop :=
  ∀ s ∈ ℱ, ∀ t ∈ ℱ, InitSeg s t → s = t

/-- `M` accepts `s` (with respect to `ℱ`) if there is `t ∈ ℱ` comparable with `s`
such that `t \ s ⊆ M`. -/
def Accepts (ℱ : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) : Prop :=
  ∃ t ∈ ℱ, (InitSeg t s ∨ (InitSeg s t ∧ ∀ x ∈ t, x ∉ s → x ∈ M))

/-- `M` rejects `s` if `M` does not accept `s`. -/
def Rejects (ℱ : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) : Prop :=
  ¬ Accepts ℱ s M

/-- `M` strongly accepts `s` if every infinite subset `N ⊆ M` accepts `s`. -/
def StronglyAccepts (ℱ : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) : Prop :=
  ∀ N ⊆ M, N.Infinite → Accepts ℱ s N

/-- `M` decides `s` if `M` either rejects `s` or strongly accepts `s`. -/
def Decides (ℱ : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) : Prop :=
  Rejects ℱ s M ∨ StronglyAccepts ℱ s M

/-- `M` decides all its finite subsets. -/
def DecidesSubsets (ℱ : Set (Finset ℕ)) (M : Set ℕ) : Prop :=
  ∀ s : Finset ℕ, (s : Set ℕ) ⊆ M → Decides ℱ s M

lemma accepts_mono {ℱ : Set (Finset ℕ)} {s : Finset ℕ} {M N : Set ℕ}
    (hNM : N ⊆ M) (h : Accepts ℱ s N) : Accepts ℱ s M := by
  obtain ⟨t, ht, hcomp⟩ := h
  refine ⟨t, ht, hcomp.imp_right fun ⟨hst, hsub⟩ => ⟨hst, fun x hxt hxs => hNM (hsub x hxt hxs)⟩⟩

lemma rejects_mono {ℱ : Set (Finset ℕ)} {s : Finset ℕ} {M N : Set ℕ}
    (hNM : N ⊆ M) (h : Rejects ℱ s M) : Rejects ℱ s N :=
  fun hN => h (accepts_mono hNM hN)

lemma stronglyAccepts_mono {ℱ : Set (Finset ℕ)} {s : Finset ℕ} {M N : Set ℕ}
    (hNM : N ⊆ M) (h : StronglyAccepts ℱ s M) : StronglyAccepts ℱ s N :=
  fun K hKN hKinf => h K (hKN.trans hNM) hKinf

lemma decides_mono {ℱ : Set (Finset ℕ)} {s : Finset ℕ} {M N : Set ℕ}
    (hNM : N ⊆ M) (h : Decides ℱ s M) : Decides ℱ s N :=
  h.imp (rejects_mono hNM) (stronglyAccepts_mono hNM)

/-- Elements of `M` that are `< strictBound s` are irrelevant to `Accepts ℱ s M`. -/
lemma accepts_iff_tail (ℱ : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) :
    Accepts ℱ s M ↔ Accepts ℱ s (M ∩ {n | strictBound s ≤ n}) := by
  constructor
  · rintro ⟨t, ht, hts | ⟨hst, hsub⟩⟩
    · exact ⟨t, ht, Or.inl hts⟩
    · refine ⟨t, ht, Or.inr ⟨hst, fun x hxt hxs => ⟨hsub x hxt hxs, ?_⟩⟩⟩
      by_contra hlt
      have hlt' : x < s.sup (· + 1) := Nat.lt_of_not_ge hlt
      obtain ⟨y, hys, hy⟩ : ∃ y ∈ s, x < y + 1 := by
        rw [Finset.lt_sup_iff] at hlt'
        exact hlt'
      have hyx : y < x := hst.2 y hys x hxt hxs
      omega
  · exact accepts_mono Set.inter_subset_left

lemma rejects_iff_tail (ℱ : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) :
    Rejects ℱ s M ↔ Rejects ℱ s (M ∩ {n | strictBound s ≤ n}) :=
  not_congr (accepts_iff_tail ℱ s M)

lemma stronglyAccepts_iff_tail (ℱ : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) :
    StronglyAccepts ℱ s M ↔ StronglyAccepts ℱ s (M ∩ {n | strictBound s ≤ n}) := by
  constructor
  · exact stronglyAccepts_mono Set.inter_subset_left
  · intro h N hNM hNinf
    have hN' : (N ∩ {n | strictBound s ≤ n}).Infinite := by
      have hdiff : N \ (N ∩ {n | strictBound s ≤ n}) ⊆ Finset.range (strictBound s) := by
        intro x ⟨_, hx⟩
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le] at hx
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hx ‹_›))
      exact hNinf.sdiff ((Finset.finite_toSet _).subset hdiff) |> fun hinf =>
        hinf.mono (by intro x ⟨hx1, hx2⟩; simp only [Set.mem_sdiff, not_and, not_not] at hx2; exact hx2 hx1)
    have hacc := h (N ∩ {n | strictBound s ≤ n}) (Set.inter_subset_inter_left _ hNM) hN'
    exact (accepts_iff_tail ℱ s N).mpr hacc

lemma decides_iff_tail (ℱ : Set (Finset ℕ)) (s : Finset ℕ) (M : Set ℕ) :
    Decides ℱ s M ↔ Decides ℱ s (M ∩ {n | strictBound s ≤ n}) :=
  or_congr (rejects_iff_tail ℱ s M) (stronglyAccepts_iff_tail ℱ s M)

/-- Tail of an infinite set `M ⊆ ℕ` above `k` is still infinite. -/
lemma infinite_tail {M : Set ℕ} (hM : M.Infinite) (k : ℕ) :
    (M ∩ {n | k ≤ n}).Infinite := by
  have hfin : (M \ (M ∩ {n | k ≤ n})).Finite := by
    apply (Finset.finite_toSet (Finset.range k)).subset
    intro x ⟨hxM, hx⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le] at hx
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hx hxM))
  have heq : M ∩ {n | k ≤ n} = M \ (M \ (M ∩ {n | k ≤ n})) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]; tauto
  rw [heq]
  exact hM.sdiff hfin

/-- Observation 4.2(2): every infinite `M` has an infinite subset `N ⊆ M` deciding `s`. -/
lemma exists_infinite_decides (ℱ : Set (Finset ℕ)) (s : Finset ℕ) {M : Set ℕ} (hM : M.Infinite) :
    ∃ N ⊆ M, N.Infinite ∧ Decides ℱ s N := by
  by_cases h : StronglyAccepts ℱ s M
  · exact ⟨M, Subset.rfl, hM, Or.inr h⟩
  · unfold StronglyAccepts at h
    push Not at h
    obtain ⟨N, hNM, hNinf, hNrej⟩ := h
    exact ⟨N, hNM, hNinf, Or.inl hNrej⟩

/-- Refining an infinite set to decide all subsets of a finite set `S`. -/
lemma exists_infinite_decides_powerset (ℱ : Set (Finset ℕ)) (S : Finset ℕ)
    {M : Set ℕ} (hM : M.Infinite) :
    ∃ N ⊆ M, N.Infinite ∧ ∀ T ⊆ S, Decides ℱ T N := by
  have hgen : ∀ (L : List (Finset ℕ)) {M : Set ℕ}, M.Infinite →
      ∃ N ⊆ M, N.Infinite ∧ ∀ T ∈ L, Decides ℱ T N := by
    intro L
    induction L with
    | nil => intro M hM; exact ⟨M, Subset.rfl, hM, by simp⟩
    | cons a l ih =>
      intro M hM
      obtain ⟨N₁, hN₁M, hN₁inf, hdec⟩ := exists_infinite_decides ℱ a hM
      obtain ⟨N₂, hN₂N₁, hN₂inf, hdecl⟩ := ih hN₁inf
      refine ⟨N₂, hN₂N₁.trans hN₁M, hN₂inf, fun T hT => ?_⟩
      rcases List.mem_cons.mp hT with rfl | hTl
      · exact decides_mono hN₂N₁ hdec
      · exact hdecl T hTl
  obtain ⟨N, hNM, hNinf, hdec⟩ := hgen S.powerset.toList hM
  refine ⟨N, hNM, hNinf, fun T hTS => hdec T (Finset.mem_toList.mpr (Finset.mem_powerset.mpr hTS))⟩

/-- Lemma 4.3: Every infinite `M ⊆ ℕ` has an infinite subset `B ⊆ M` deciding all its finite subsets. -/
lemma exists_infinite_decidesSubsets (ℱ : Set (Finset ℕ)) {M : Set ℕ} (hM : M.Infinite) :
    ∃ B ⊆ M, B.Infinite ∧ DecidesSubsets ℱ B := by
  -- Construct `(s_n, A_n)` recursively: `s_n : Finset ℕ`, `A_n : Set ℕ` infinite,
  -- `A_n ⊆ M`, `s_n ⊆ M`, `∀ T ⊆ s_n, Decides ℱ T A_n`, `∀ x ∈ s_n, ∀ y ∈ A_n, x < y`.
  let State := { p : Finset ℕ × Set ℕ //
    (p.1 : Set ℕ) ⊆ M ∧ p.2 ⊆ M ∧ p.2.Infinite ∧
    (∀ T ⊆ p.1, Decides ℱ T p.2) ∧
    (∀ x ∈ p.1, ∀ y ∈ p.2, x < y) }
  let hex0 := exists_infinite_decides_powerset ℱ ∅ hM
  let hinit : State :=
    ⟨(∅, Classical.choose hex0), by simp, (Classical.choose_spec hex0).1,
      (Classical.choose_spec hex0).2.1, (Classical.choose_spec hex0).2.2, by simp⟩
  let hstep : State → State := fun st => by
    let s := st.1.1
    let A := st.1.2
    have hAne : A.Nonempty := st.2.2.2.1.nonempty
    let a := Nat.find hAne
    have haA : a ∈ A := Nat.find_spec hAne
    have haM : a ∈ M := st.2.2.1 haA
    let s' := insert a s
    have hAtail : (A ∩ {n | strictBound s' ≤ n}).Infinite :=
      infinite_tail st.2.2.2.1 (strictBound s')
    let hex := exists_infinite_decides_powerset ℱ s' hAtail
    let A' := Classical.choose hex
    have hA'spec := Classical.choose_spec hex
    refine ⟨(s', A'), ?_, ?_, hA'spec.2.1, hA'spec.2.2, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
      · exact haM
      · exact st.2.1 hxs
    · exact hA'spec.1.trans (Set.inter_subset_left.trans st.2.2.1)
    · intro x hx y hy
      have hy' : strictBound s' ≤ y := (hA'spec.1 hy).2
      exact lt_of_lt_of_le (lt_strictBound hx) hy'
  let seq : ℕ → State := fun n => Nat.rec hinit (fun _ st => hstep st) n
  have hstep_s : ∀ n, (seq (n + 1)).1.1 = insert (Nat.find (seq n).2.2.2.1.nonempty) (seq n).1.1 :=
    fun _ => rfl
  have hstep_A : ∀ n, (seq (n + 1)).1.2 ⊆ (seq n).1.2 := fun n x hx => by
    have hsub := (Classical.choose_spec (exists_infinite_decides_powerset ℱ
      (insert (Nat.find (seq n).2.2.2.1.nonempty) (seq n).1.1)
      (infinite_tail (seq n).2.2.2.1
        (strictBound (insert (Nat.find (seq n).2.2.2.1.nonempty) (seq n).1.1))))).1
    exact (hsub hx).1
  have hmono_s : ∀ {i j}, i ≤ j → (seq i).1.1 ⊆ (seq j).1.1 := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.rfl
    | @step k _ ih =>
      rw [hstep_s k]
      exact ih.trans (Finset.subset_insert _ _)
  have hanti_A : ∀ {i j}, i ≤ j → (seq j).1.2 ⊆ (seq i).1.2 := by
    intro i j hij
    induction hij with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hstep_A k).trans ih
  have hcard : ∀ n, (seq n).1.1.card = n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [hstep_s k, Finset.card_insert_of_notMem, ih]
      intro hmem
      have hlt := (seq k).2.2.2.2.2 _ hmem _ (Nat.find_spec (seq k).2.2.2.1.nonempty)
      exact lt_irrefl _ hlt
  let B : Set ℕ := ⋃ n, ((seq n).1.1 : Set ℕ)
  have hBM : B ⊆ M := by
    rintro x ⟨_, ⟨n, rfl⟩, hx⟩
    exact (seq n).2.1 hx
  have hBinf : B.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro k
    by_contra hall
    push Not at hall
    have hcard2 : (seq (k + 2)).1.1.card = k + 2 := hcard (k + 2)
    have hsub2 : (seq (k + 2)).1.1 ⊆ Finset.range (k + 1) := by
      intro x hx
      have hxB : x ∈ B := Set.mem_iUnion.mpr ⟨k + 2, hx⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hall x hxB))
    have hle2 := Finset.card_le_card hsub2
    rw [hcard2, Finset.card_range] at hle2
    omega
  have hB_tail : ∀ n, B ∩ {x | strictBound (seq n).1.1 ≤ x} ⊆ (seq n).1.2 := by
    intro n x ⟨hxB, hxge⟩
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxB
    have hnot : x ∉ (seq n).1.1 := fun h => not_lt.mpr hxge (lt_strictBound h)
    have hnm : n < m := by
      by_contra hle
      push Not at hle
      exact hnot (hmono_s hle hxm)
    -- Find the smallest k > n with x ∈ (seq k).1.1
    have hex : ∃ k, n < k ∧ x ∈ (seq k).1.1 := ⟨m, hnm, hxm⟩
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hxk' : x ∉ (seq k').1.1 := by
      by_cases hnk' : n < k'
      · exact fun h => Nat.find_min hex (by omega : k' < k) ⟨hnk', h⟩
      · have hle : k' ≤ n := by omega
        exact fun h => hnot (hmono_s hle h)
    have hk2 : x ∈ (seq k).1.1 := hk.2
    rw [hk', hstep_s k'] at hk2
    rcases Finset.mem_insert.mp hk2 with rfl | hmem
    · exact hanti_A (by omega : n ≤ k') (Nat.find_spec (seq k').2.2.2.1.nonempty)
    · exact absurd hmem hxk'
  refine ⟨B, hBM, hBinf, fun s hsB => ?_⟩
  -- Since `s` is finite and `s ⊆ ⋃ n, (seq n).1.1`, `s ⊆ (seq N).1.1` for some `N`.
  have hexN : ∃ N, s ⊆ (seq N).1.1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | @insert a t _ ih =>
      have haB : a ∈ B := hsB (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
      have htB : (t : Set ℕ) ⊆ B := (Finset.coe_subset.mpr (Finset.subset_insert a t)).trans hsB
      obtain ⟨N₁, hN₁⟩ := Set.mem_iUnion.mp haB
      obtain ⟨N₂, hN₂⟩ := ih htB
      refine ⟨max N₁ N₂, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
      · exact hmono_s (le_max_left N₁ N₂) hN₁
      · exact hN₂.trans (hmono_s (le_max_right N₁ N₂))
  by_cases hs_empty : s = ∅
  · subst hs_empty
    have hdec0 : Decides ℱ ∅ (seq 0).1.2 := (seq 0).2.2.2.2.1 ∅ (Finset.empty_subset _)
    have hsub0 : B ⊆ (seq 0).1.2 := by
      have h := hB_tail 0
      have h0 : (seq 0).1.1 = ∅ := rfl
      rw [h0, strictBound_empty] at h
      simpa using h
    exact decides_mono hsub0 hdec0
  · let N₀ := Nat.find hexN
    have hsN₀ : s ⊆ (seq N₀).1.1 := Nat.find_spec hexN
    have hN₀pos : 0 < N₀ := by
      by_contra h0
      have hN₀0 : N₀ = 0 := by omega
      rw [hN₀0] at hsN₀
      have h0' : (seq 0).1.1 = ∅ := rfl
      rw [h0', Finset.subset_empty] at hsN₀
      exact hs_empty hsN₀
    obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN₀pos)
    have hnotK : ¬ s ⊆ (seq K).1.1 := Nat.find_min hexN (by omega : K < N₀)
    let aK := Nat.find (seq K).2.2.2.1.nonempty
    have haKs : aK ∈ s := by
      by_contra hna
      apply hnotK
      intro x hx
      have hx' := hsN₀ hx
      rw [hK, hstep_s K] at hx'
      rcases Finset.mem_insert.mp hx' with rfl | hmem
      · exact absurd hx hna
      · exact hmem
    have hsb_eq : strictBound (seq N₀).1.1 ≤ strictBound s := by
      apply Finset.sup_le
      intro x hx
      rw [hK, hstep_s K] at hx
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · exact Finset.le_sup (f := (· + 1)) haKs
      · have hlt : x < aK := (seq K).2.2.2.2.2 x hmem aK (Nat.find_spec (seq K).2.2.2.1.nonempty)
        have hle : aK + 1 ≤ strictBound s := Finset.le_sup (f := (· + 1)) haKs
        omega
    have hsubN₀ : B ∩ {x | strictBound s ≤ x} ⊆ (seq N₀).1.2 := by
      intro x ⟨hxB, hxge⟩
      exact hB_tail N₀ ⟨hxB, hsb_eq.trans hxge⟩
    rw [decides_iff_tail]
    exact decides_mono hsubN₀ ((seq N₀).2.2.2.2.1 s hsN₀)

/-- Lemma 4.4: If `B` decides all its finite subsets and strongly accepts `s ⊆ B`,
then `B` strongly accepts `insert n s` for all but finitely many `n ∈ B`. -/
lemma finite_not_stronglyAccepts_insert {ℱ : Set (Finset ℕ)} {B : Set ℕ}
    (_hBinf : B.Infinite) (hdec : DecidesSubsets ℱ B)
    {s : Finset ℕ} (hsB : (s : Set ℕ) ⊆ B) (hacc : StronglyAccepts ℱ s B) :
    {n ∈ B | strictBound s ≤ n ∧ ¬ StronglyAccepts ℱ (insert n s) B}.Finite := by
  by_contra hinf
  let C : Set ℕ := {n ∈ B | strictBound s ≤ n ∧ ¬ StronglyAccepts ℱ (insert n s) B}
  have hCinf : C.Infinite := hinf
  have hCB : C ⊆ B := fun _ hx => hx.1
  have hCacc : Accepts ℱ s C := hacc C hCB hCinf
  obtain ⟨t, htℱ, hts | ⟨hst, hsub⟩⟩ := hCacc
  · -- `InitSeg t s`: then `InitSeg t (insert n s)` for any `n ∈ C`!
    obtain ⟨n, hnC⟩ := hCinf.nonempty
    have hnB : n ∈ B := hnC.1
    have hns_sub : ((insert n s : Finset ℕ) : Set ℕ) ⊆ B := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
      · exact hnB
      · exact hsB hxs
    have hrej : Rejects ℱ (insert n s) B :=
      (hdec (insert n s) hns_sub).resolve_right hnC.2.2
    apply hrej
    refine ⟨t, htℱ, Or.inl ?_⟩
    refine initSeg_trans hts ⟨Finset.subset_insert n s, fun x hxs y hy hys => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hys'
    · exact lt_of_lt_of_le (lt_strictBound hxs) hnC.2.1
    · exact absurd hys' hys
  · -- `InitSeg s t` and `t \ s ⊆ C`.
    by_cases hteq : t = s
    · rw [hteq] at htℱ
      obtain ⟨n, hnC⟩ := hCinf.nonempty
      have hns_sub : ((insert n s : Finset ℕ) : Set ℕ) ⊆ B := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
        · exact hnC.1
        · exact hsB hxs
      have hrej : Rejects ℱ (insert n s) B :=
        (hdec (insert n s) hns_sub).resolve_right hnC.2.2
      apply hrej
      refine ⟨s, htℱ, Or.inl ⟨Finset.subset_insert n s, fun x hxs y hy hys => ?_⟩⟩
      rcases Finset.mem_insert.mp hy with rfl | hys'
      · exact lt_of_lt_of_le (lt_strictBound hxs) hnC.2.1
      · exact absurd hys' hys
    · have hdiff_ne : (t \ s).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hts'
        exact hteq (Finset.Subset.antisymm hts' hst.1)
      let n := (t \ s).min' hdiff_ne
      have hn_mem_diff : n ∈ t \ s := Finset.min'_mem (t \ s) hdiff_ne
      have hn_t : n ∈ t := (Finset.mem_sdiff.mp hn_mem_diff).1
      have hn_ns : n ∉ s := (Finset.mem_sdiff.mp hn_mem_diff).2
      have hnC : n ∈ C := hsub n hn_t hn_ns
      have hns_sub : ((insert n s : Finset ℕ) : Set ℕ) ⊆ B := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
        · exact hnC.1
        · exact hsB hxs
      have hrej : Rejects ℱ (insert n s) B :=
        (hdec (insert n s) hns_sub).resolve_right hnC.2.2
      apply hrej
      refine ⟨t, htℱ, Or.inr ⟨?_, fun x hxt hxns => ?_⟩⟩
      · exact initSeg_insert_of_gt hst hn_t
          (fun x hxs => lt_of_lt_of_le (lt_strictBound hxs) hnC.2.1)
          (fun y hyt hyns => Finset.min'_le (t \ s) y (Finset.mem_sdiff.mpr ⟨hyt, hyns⟩))
      · have hxs : x ∉ s := fun h => hxns (Finset.mem_insert_of_mem h)
        exact hCB (hsub x hxt hxs)

/-- Lemma 1.19+: Diagonalize Lemma 4.4 to obtain an infinite `N ⊆ B` such that
whenever `s ⊆ N` is strongly accepted by `N` and `n ∈ N` with `strictBound s ≤ n`,
`N` also strongly accepts `insert n s`. -/
lemma exists_stronglyAccepts_closed {ℱ : Set (Finset ℕ)} {B : Set ℕ}
    (hBinf : B.Infinite) (hdec : DecidesSubsets ℱ B) :
    ∃ N ⊆ B, N.Infinite ∧ DecidesSubsets ℱ N ∧
      ∀ s : Finset ℕ, (s : Set ℕ) ⊆ N → StronglyAccepts ℱ s N →
        ∀ n ∈ N, strictBound s ≤ n → StronglyAccepts ℱ (insert n s) N := by
  -- For any `s ⊆ B`, let `bad s = {n ∈ B | strictBound s ≤ n ∧ ¬ StronglyAccepts ℱ (insert n s) B}`
  -- if `StronglyAccepts ℱ s B`, else `∅`. Each `bad s` is finite, so has a strict upper bound `bound s`.
  have hbad_fin : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ B → StronglyAccepts ℱ s B →
      ∃ m : ℕ, ∀ n ∈ B, m ≤ n → StronglyAccepts ℱ (insert n s) B := by
    intro s hsB hacc
    have hfin := finite_not_stronglyAccepts_insert hBinf hdec hsB hacc
    obtain ⟨m, hm⟩ := hfin.bddAbove
    refine ⟨max (strictBound s) (m + 1), fun n hnB hge => ?_⟩
    by_contra hnot
    have hmem : n ∈ {n ∈ B | strictBound s ≤ n ∧ ¬ StronglyAccepts ℱ (insert n s) B} :=
      ⟨hnB, le_trans (le_max_left _ _) hge, hnot⟩
    have hle := hm hmem
    omega
  -- Recursively pick `a_0 < a_1 < ...` in `B` so that `a_k` exceeds the bad-bounds of all subsets of `{a_0, ..., a_{k-1}}`.
  let boundFor (S : Finset ℕ) (hSB : (S : Set ℕ) ⊆ B) : ℕ :=
    S.powerset.attach.sup fun ⟨T, hT⟩ =>
      if h : StronglyAccepts ℱ T B then
        Classical.choose (hbad_fin T ((Finset.coe_subset.mpr (Finset.mem_powerset.mp hT)).trans hSB) h)
      else 0
  let State := { S : Finset ℕ // (S : Set ℕ) ⊆ B }
  let step : State → State := fun ⟨S, hSB⟩ => by
    let m := max (strictBound S) (boundFor S hSB)
    have hne : (B ∩ {n | m ≤ n}).Nonempty := (infinite_tail hBinf m).nonempty
    let a := Nat.find hne
    have ha : a ∈ B ∩ {n | m ≤ n} := Nat.find_spec hne
    refine ⟨insert a S, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hmem
    · exact ha.1
    · exact hSB hmem
  let seq : ℕ → State := fun k => Nat.rec ⟨∅, by simp⟩ (fun _ st => step st) k
  have hmono : ∀ {i j}, i ≤ j → (seq i).1 ⊆ (seq j).1 := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.rfl
    | @step k _ ih => exact ih.trans (Finset.subset_insert _ _)
  have hcard : ∀ k, (seq k).1.card = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show (insert _ (seq k).1).card = k + 1
      rw [Finset.card_insert_of_notMem, ih]
      intro hmem
      have hge : max (strictBound (seq k).1) (boundFor (seq k).1 (seq k).2) ≤
          Nat.find (infinite_tail hBinf
            (max (strictBound (seq k).1) (boundFor (seq k).1 (seq k).2))).nonempty :=
        (Nat.find_spec (infinite_tail hBinf
          (max (strictBound (seq k).1) (boundFor (seq k).1 (seq k).2))).nonempty).2
      have hlt : _ < strictBound (seq k).1 := lt_strictBound hmem
      have hle : strictBound (seq k).1 ≤ max (strictBound (seq k).1) (boundFor (seq k).1 (seq k).2) :=
        le_max_left _ _
      omega
  let N : Set ℕ := ⋃ k, ((seq k).1 : Set ℕ)
  have hNB : N ⊆ B := by
    rintro x ⟨_, ⟨k, rfl⟩, hx⟩
    exact (seq k).2 hx
  have hNinf : N.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro m
    by_contra hall
    push Not at hall
    have hsub : (seq (m + 2)).1 ⊆ Finset.range (m + 1) := by
      intro x hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hall x (Set.mem_iUnion.mpr ⟨m + 2, hx⟩)))
    have hle := Finset.card_le_card hsub
    rw [hcard (m + 2), Finset.card_range] at hle
    omega
  have hdecN : DecidesSubsets ℱ N := fun s hsN => decides_mono hNB (hdec s (hsN.trans hNB))
  refine ⟨N, hNB, hNinf, hdecN, fun s hsN haccN n hnN hns => ?_⟩
  have haccB : StronglyAccepts ℱ s B := by
    rcases hdec s (hsN.trans hNB) with hrejB | haccB
    · exfalso
      have hrejN : Rejects ℱ s N := rejects_mono hNB hrejB
      exact hrejN (haccN N Subset.rfl hNinf)
    · exact haccB
  -- Find the exact stage `k` where `n` was added to `seq (k + 1)`.
  obtain ⟨m, hnm⟩ := Set.mem_iUnion.mp hnN
  have hex : ∃ k, n ∈ (seq k).1 := ⟨m, hnm⟩
  let k₀ := Nat.find hex
  have hk₀ : n ∈ (seq k₀).1 := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have h0' : k₀ = 0 := by omega
    rw [h0'] at hk₀
    exact absurd hk₀ (by simp [seq])
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk₀_pos)
  have hnk : n ∉ (seq k).1 := Nat.find_min hex (by omega : k < k₀)
  have hn_eq : n = Nat.find (infinite_tail hBinf
      (max (strictBound (seq k).1) (boundFor (seq k).1 (seq k).2))).nonempty := by
    rw [hk] at hk₀
    rcases Finset.mem_insert.mp hk₀ with h | h
    · exact h
    · exact absurd h hnk
  -- Every element of `s` is `< n`, hence must have been added BEFORE stage `k + 1`, so `s ⊆ (seq k).1`!
  have hs_sub_k : s ⊆ (seq k).1 := by
    intro x hxs
    have hxn : x < n := lt_of_lt_of_le (lt_strictBound hxs) hns
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hsN hxs)
    have hex_x : ∃ j', x ∈ (seq j').1 := ⟨j, hxj⟩
    let j₀ := Nat.find hex_x
    have hj₀ : x ∈ (seq j₀).1 := Nat.find_spec hex_x
    have hj₀_le : j₀ ≤ k := by
      by_contra hgt
      push Not at hgt
      -- `k₀ = k + 1 ≤ j₀`, so `n ∈ (seq k₀).1 ⊆ (seq (j₀ - 1)).1`!
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₀ ≠ 0)
      have hxj' : x ∉ (seq j').1 := Nat.find_min hex_x (by omega : j' < j₀)
      have hx_eq : x = Nat.find (infinite_tail hBinf
          (max (strictBound (seq j').1) (boundFor (seq j').1 (seq j').2))).nonempty := by
        rw [hj'] at hj₀
        rcases Finset.mem_insert.mp hj₀ with h | h
        · exact h
        · exact absurd h hxj'
      by_cases hj'k : j' = k
      · subst hj'k
        rw [hx_eq, ← hn_eq] at hxn
        exact lt_irrefl _ hxn
      · have hnj' : n ∈ (seq j').1 := hmono (by omega : k₀ ≤ j') hk₀
        have hx_ge : strictBound (seq j').1 ≤ x := by
          rw [hx_eq]
          exact le_trans (le_max_left _ _) (Nat.find_spec (infinite_tail hBinf _).nonempty).2
        have hlt := lt_strictBound hnj'
        omega
    exact hmono hj₀_le hj₀
  -- Now `n ≥ boundFor (seq k).1 (seq k).2 ≥ Choose (hbad_fin s ...)`, so `StronglyAccepts ℱ (insert n s) B`!
  have hn_ge_bound : boundFor (seq k).1 (seq k).2 ≤ n := by
    rw [hn_eq]
    exact le_trans (le_max_right _ _) (Nat.find_spec (infinite_tail hBinf _).nonempty).2
  have hs_mem_pow : s ∈ (seq k).1.powerset := Finset.mem_powerset.mpr hs_sub_k
  have hle_choose : Classical.choose (hbad_fin s ((Finset.coe_subset.mpr hs_sub_k).trans (seq k).2) haccB)
      ≤ boundFor (seq k).1 (seq k).2 := by
    have hle := Finset.le_sup (s := (seq k).1.powerset.attach)
      (f := fun (p : {T // T ∈ (seq k).1.powerset}) =>
        if h : StronglyAccepts ℱ p.1 B then
          Classical.choose (hbad_fin p.1 ((Finset.coe_subset.mpr (Finset.mem_powerset.mp p.2)).trans (seq k).2) h)
        else 0)
      (Finset.mem_attach _ ⟨s, hs_mem_pow⟩)
    simpa [haccB] using hle
  have hacc_ins_B : StronglyAccepts ℱ (insert n s) B :=
    Classical.choose_spec (hbad_fin s ((Finset.coe_subset.mpr hs_sub_k).trans (seq k).2) haccB)
      n (hNB hnN) (hle_choose.trans hn_ge_bound)
  exact stronglyAccepts_mono hNB hacc_ins_B

/-- **Nash–Williams Partition Theorem (2-color version)**:
For any thin family `ℱ` of finite subsets of `ℕ`, any 2-coloring `c : Finset ℕ → Bool`,
and any infinite set `M ⊆ ℕ`, there exist a color `b : Bool` and an infinite subset `N ⊆ M`
such that every `s ∈ ℱ` with `(s : Set ℕ) ⊆ N` has `c s = b`. -/
theorem nash_williams_two {ℱ : Set (Finset ℕ)} (hℱ : Thin ℱ)
    (c : Finset ℕ → Bool) {M : Set ℕ} (hM : M.Infinite) :
    ∃ (b : Bool) (N : Set ℕ), N ⊆ M ∧ N.Infinite ∧
      ∀ s ∈ ℱ, (s : Set ℕ) ⊆ N → c s = b := by
  let ℱ₀ : Set (Finset ℕ) := {s ∈ ℱ | c s = false}
  obtain ⟨B, hBM, hBinf, hdecB⟩ := exists_infinite_decidesSubsets ℱ₀ hM
  obtain ⟨N, hNB, hNinf, hdecN, hclosed⟩ := exists_stronglyAccepts_closed hBinf hdecB
  rcases hdecN ∅ (by simp) with hrej | hacc
  · -- `N` rejects `∅` w.r.t. `ℱ₀`, so no `s ∈ ℱ₀` is a subset of `N`!
    refine ⟨true, N, hNB.trans hBM, hNinf, fun s hsℱ hsN => ?_⟩
    by_contra hne
    have hfalse : c s = false := Bool.eq_false_iff.mpr hne
    apply hrej
    exact ⟨s, ⟨hsℱ, hfalse⟩, Or.inr ⟨initSeg_empty s, fun x hx _ => hsN hx⟩⟩
  · -- `N` strongly accepts `∅` w.r.t. `ℱ₀`, hence by induction strongly accepts EVERY finite subset `s ⊆ N`!
    have hall : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ N → StronglyAccepts ℱ₀ s N := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        intro hsN
        by_cases hemp : s = ∅
        · subst hemp; exact hacc
        · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
          let m := s.max' hne
          have hm : m ∈ s := Finset.max'_mem s hne
          let s' := s.erase m
          have hs'_lt : s' ⊂ s := Finset.erase_ssubset hm
          have hs'_sub : (s' : Set ℕ) ⊆ N := (Finset.coe_subset.mpr (Finset.erase_subset m s)).trans hsN
          have hacc' : StronglyAccepts ℱ₀ s' N := ih s' hs'_lt hs'_sub
          have hge : strictBound s' ≤ m := by
            apply Finset.sup_le
            intro x hx
            have hxs : x ∈ s := Finset.mem_of_mem_erase hx
            have hxne : x ≠ m := Finset.ne_of_mem_erase hx
            have hle : x ≤ m := Finset.le_max' s x hxs
            omega
          have hres := hclosed s' hs'_sub hacc' m (hsN hm) hge
          rwa [Finset.insert_erase hm] at hres
    refine ⟨false, N, hNB.trans hBM, hNinf, fun s hsℱ hsN => ?_⟩
    by_contra hne
    have ⟨t, ⟨htℱ, ht0⟩, hcomp⟩ := hall s hsN N Subset.rfl hNinf
    have hts : t = s := by
      rcases hcomp with hts | ⟨hst, _⟩
      · exact hℱ t htℱ s hsℱ hts
      · exact (hℱ s hsℱ t htℱ hst).symm
    subst hts
    exact hne ht0

end Erdos590Larson
