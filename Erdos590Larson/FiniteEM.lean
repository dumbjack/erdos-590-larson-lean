module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Pairing
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.Exponential

@[expose] public section

/-!
# Finite-Exponent Erdős–Milner Partition Theorem

We prove that for all `n ≥ 1` and `m ≥ 1`,
$$\omega^{1 + (n - 1)(m - 1)} \to (\omega^n, m)^2.$$

The proof proceeds by induction on `m` using a direct dovetailing construction:
if every vertex has blue-neighborhood of order type `< ω ^ b` (with `b ≥ 1`), then
`ω ^ (b + (a - 1)) = ω ^ b * ω ^ (a - 1)` contains a red clique of order type `ω ^ a`,
because finite unions of subsets of order type `< ω ^ b` still have order type `< ω ^ b`.
-/

namespace Erdos590Larson

open Ordinal Set
open scoped Classical

/-! ### Helper Lemmas on Order Types of Subsets -/

/-- If every element of `s` is strictly less than every element of `t`, then
`typeLT (s ∪ t) = typeLT s + typeLT t`. -/
lemma typeLT_union_of_lt {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {s t : Set α} (hlt : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    typeLT (↑(s ∪ t) : Type _) = typeLT (↑s : Type _) + typeLT (↑t : Type _) := by
  have hdisj : Disjoint s t := Set.disjoint_left.mpr fun x hxs hxt => lt_irrefl x (hlt x hxs x hxt)
  let e : (↑(s ∪ t) : Type _) ≃o ((↑s : Type _) ⊕ₗ (↑t : Type _)) :=
    { toFun := fun x =>
        if h : x.1 ∈ s then toLex (Sum.inl ⟨x.1, h⟩)
        else toLex (Sum.inr ⟨x.1, x.2.resolve_left h⟩)
      invFun := fun z =>
        match ofLex z with
        | Sum.inl x => ⟨x.1, Or.inl x.2⟩
        | Sum.inr y => ⟨y.1, Or.inr y.2⟩
      left_inv := fun ⟨x, hx⟩ => by
        by_cases hxs : x ∈ s
        · simp [hxs]
        · simp [hxs]
      right_inv := fun z => by
        change (let w := match ofLex z with | Sum.inl x => (⟨x.1, Or.inl x.2⟩ : ↑(s ∪ t)) | Sum.inr y => ⟨y.1, Or.inr y.2⟩;
          if h : w.1 ∈ s then toLex (Sum.inl ⟨w.1, h⟩) else toLex (Sum.inr ⟨w.1, w.2.resolve_left h⟩)) = z
        rcases h : ofLex z with x | y
        · have hxs : x.1 ∈ s := x.2
          have hz : z = toLex (Sum.inl x) := by rw [← h]; rfl
          rw [hz]
          simp [hxs]
        · have hys : y.1 ∉ s := fun hxs => Set.disjoint_left.mp hdisj hxs y.2
          have hz : z = toLex (Sum.inr y) := by rw [← h]; rfl
          rw [hz]
          simp [hys]
      map_rel_iff' := by
        intro ⟨x, hx⟩ ⟨y, hy⟩
        by_cases hxs : x ∈ s <;> by_cases hys : y ∈ s
        · simp [hxs, hys]
        · have hyt : y ∈ t := hy.resolve_left hys
          have hxy : x < y := hlt x hxs y hyt
          simp [hxs, hys, le_of_lt hxy]
        · have hxt : x ∈ t := hx.resolve_left hxs
          have hyx : y < x := hlt y hys x hxt
          simp [hxs, hys, not_le.mpr hyx]
        · simp [hxs, hys] }
  rw [Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩, Ordinal.type_lt_sum_lex]

/-- Order-embedding `s` into `t` implies `typeLT s ≤ typeLT t`. -/
lemma typeLT_le_of_orderEmbedding {α β : Type u} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] (f : α ↪o β) :
    typeLT α ≤ typeLT β :=
  Ordinal.type_le_iff'.mpr ⟨⟨⟨f, f.injective⟩, f.lt_iff_lt⟩⟩

/-- A subset of `α` with order type `< 1` is empty. -/
lemma eq_empty_of_typeLT_lt_one {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {s : Set α} (h : typeLT (↑s : Type _) < 1) : s = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : (1 : Ordinal) ≤ typeLT (↑s : Type _) := by
    have hpos : (0 : Ordinal) < typeLT (↑s : Type _) := by
      rw [pos_iff_ne_zero, ne_eq, Ordinal.type_eq_zero_iff_isEmpty, not_isEmpty_iff]
      exact ⟨⟨x, hx⟩⟩
    exact Order.one_le_iff_pos.mpr hpos
  exact not_lt_of_ge h1 h

/-- For `k : ℕ`, `α * (k + 1) = α + α * k` in `Ordinal`. -/
lemma mul_natCast_succ (α : Ordinal) (k : ℕ) :
    α * ((k + 1 : ℕ) : Ordinal) = α + α * (k : Ordinal) := by
  have h : ((k + 1 : ℕ) : Ordinal) = 1 + (k : Ordinal) := by
    have : k + 1 = 1 + k := Nat.add_comm k 1
    rw [this, Nat.cast_add, Nat.cast_one]
  rw [h, mul_add, mul_one]

/-- Any ordinal `< ω ^ (b + 1)` is `< ω ^ b * k` for some `k : ℕ`. -/
lemma exists_lt_omega0_opow_mul_nat {b : ℕ} {o : Ordinal}
    (ho : o < ω ^ ((b + 1 : ℕ) : Ordinal)) :
    ∃ k : ℕ, o < ω ^ (b : Ordinal) * (k : Ordinal) := by
  have heq : ω ^ ((b + 1 : ℕ) : Ordinal) = ω ^ (b : Ordinal) * ω := by
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
  rw [heq] at ho
  have hpos : (0 : Ordinal) < ω ^ (b : Ordinal) := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hdiv : o / ω ^ (b : Ordinal) < ω :=
    (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mp ho
  rw [Ordinal.lt_omega0] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨k + 1, ?_⟩
  have hlt := Ordinal.lt_mul_succ_div o (ne_of_gt hpos)
  rw [hk] at hlt
  simpa [Nat.cast_add, Nat.cast_one] using hlt

/-- **Closure of `< ω ^ b` under binary unions** for subsets of any well-ordered type. -/
lemma typeLT_union_lt_omega0_opow (b : ℕ) :
    ∀ {α : Type*} [LinearOrder α] [WellFoundedLT α] (s t : Set α),
      typeLT (↑s : Type _) < ω ^ (b : Ordinal) →
      typeLT (↑t : Type _) < ω ^ (b : Ordinal) →
      typeLT (↑(s ∪ t) : Type _) < ω ^ (b : Ordinal) := by
  induction b with
  | zero =>
    intro α _ _ s t hs ht
    simp only [Nat.cast_zero, Ordinal.opow_zero] at hs ht ⊢
    have hs0 : s = ∅ := eq_empty_of_typeLT_lt_one hs
    have ht0 : t = ∅ := eq_empty_of_typeLT_lt_one ht
    subst hs0; subst ht0
    simp
  | succ b ih =>
    intro α _ _ s t hs ht
    obtain ⟨k₁, hk₁⟩ := exists_lt_omega0_opow_mul_nat hs
    obtain ⟨k₂, hk₂⟩ := exists_lt_omega0_opow_mul_nat ht
    have hmul : ∀ n : ℕ, ∀ k₁ k₂ : ℕ, k₁ + k₂ = n →
        ∀ (s t : Set α),
          typeLT (↑s : Type _) < ω ^ (b : Ordinal) * (k₁ : Ordinal) →
          typeLT (↑t : Type _) < ω ^ (b : Ordinal) * (k₂ : Ordinal) →
          typeLT (↑(s ∪ t) : Type _) < ω ^ (b : Ordinal) * ((k₁ + k₂ : ℕ) : Ordinal) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        intro k₁ k₂ hsum s t hs' ht'
        rcases k₁ with _ | k₁'
        · simp only [Nat.cast_zero, mul_zero] at hs'
          exact absurd hs' (not_lt_zero)
        rcases k₂ with _ | k₂'
        · simp only [Nat.cast_zero, mul_zero] at ht'
          exact absurd ht' (not_lt_zero)
        -- Now `k₁ = k₁' + 1 ≥ 1` and `k₂ = k₂' + 1 ≥ 1`.
        by_contra hge
        have hge' : ω ^ (b : Ordinal) * (((k₁' + 1) + (k₂' + 1) : ℕ) : Ordinal) ≤
            typeLT (↑(s ∪ t) : Type _) := le_of_not_gt hge
        have hpos_wb : (0 : Ordinal) < ω ^ (b : Ordinal) := Ordinal.opow_pos _ Ordinal.omega0_pos
        have hwb_lt : ω ^ (b : Ordinal) < typeLT (↑(s ∪ t) : Type _) := by
          have h1 : (1 : Ordinal) < (((k₁' + 1) + (k₂' + 1) : ℕ) : Ordinal) := by
            norm_cast; omega
          have h2 : ω ^ (b : Ordinal) * 1 <
              ω ^ (b : Ordinal) * (((k₁' + 1) + (k₂' + 1) : ℕ) : Ordinal) :=
            mul_lt_mul_of_pos_left h1 hpos_wb
          rw [mul_one] at h2
          exact lt_of_lt_of_le h2 hge'
        -- Split `s ∪ t` at the element `c` whose initial segment has order type `ω ^ b`.
        let c : ↑(s ∪ t) := Ordinal.enum (· < ·) ⟨ω ^ (b : Ordinal), hwb_lt⟩
        let S₀ : Set α := {x ∈ s ∪ t | x < c.1}
        let S₁ : Set α := {x ∈ s ∪ t | c.1 ≤ x}
        have hsplit : s ∪ t = S₀ ∪ S₁ := by
          ext x; simp only [S₀, S₁, Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · intro hx
            rcases lt_or_ge x c.1 with hlt | hle
            · exact Or.inl ⟨hx, hlt⟩
            · exact Or.inr ⟨hx, hle⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hS₀_lt_S₁ : ∀ x ∈ S₀, ∀ y ∈ S₁, x < y := fun _ hx _ hy => lt_of_lt_of_le hx.2 hy.2
        have hS₀_eq : typeLT (↑S₀ : Type _) = ω ^ (b : Ordinal) := by
          let e : (↑S₀ : Type _) ≃o {z : ↑(s ∪ t) // z < c} :=
            { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
              invFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          rw [Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩]
          have hti : typeLT {z : ↑(s ∪ t) // z < c} =
              Ordinal.typein ((· < ·) : ↑(s ∪ t) → ↑(s ∪ t) → Prop) c := rfl
          rw [hti, Ordinal.typein_enum]
        have hS₀_union : S₀ = (s ∩ S₀) ∪ (t ∩ S₀) := by
          ext x; simp only [S₀, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
        have hS₁_union : S₁ = (s ∩ S₁) ∪ (t ∩ S₁) := by
          ext x; simp only [S₁, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
        have hs_split : s = (s ∩ S₀) ∪ (s ∩ S₁) := by
          ext x; simp only [S₀, S₁, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro hx
            rcases lt_or_ge x c.1 with hlt | hle
            · exact Or.inl ⟨hx, Or.inl hx, hlt⟩
            · exact Or.inr ⟨hx, Or.inl hx, hle⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have ht_split : t = (t ∩ S₀) ∪ (t ∩ S₁) := by
          ext x; simp only [S₀, S₁, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro hx
            rcases lt_or_ge x c.1 with hlt | hle
            · exact Or.inl ⟨hx, Or.inr hx, hlt⟩
            · exact Or.inr ⟨hx, Or.inr hx, hle⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        -- By `ih`, at least one of `s ∩ S₀` or `t ∩ S₀` has `typeLT ≥ ω ^ b`.
        have hcase : ω ^ (b : Ordinal) ≤ typeLT (↑(s ∩ S₀) : Type _) ∨
            ω ^ (b : Ordinal) ≤ typeLT (↑(t ∩ S₀) : Type _) := by
          by_contra hboth
          push Not at hboth
          have hlt0 := ih (s ∩ S₀) (t ∩ S₀) hboth.1 hboth.2
          rw [← hS₀_union, hS₀_eq] at hlt0
          exact lt_irrefl _ hlt0
        have htot_eq : typeLT (↑(s ∪ t) : Type _) = ω ^ (b : Ordinal) + typeLT (↑S₁ : Type _) := by
          rw [hsplit, typeLT_union_of_lt hS₀_lt_S₁, hS₀_eq]
        rcases hcase with hs₀_ge | ht₀_ge
        · -- `s ∩ S₀` absorbs one copy of `ω ^ b`, so `typeLT (s ∩ S₁) < ω ^ b * k₁'`.
          have hs_eq : typeLT (↑s : Type _) =
              typeLT (↑(s ∩ S₀) : Type _) + typeLT (↑(s ∩ S₁) : Type _) := by
            conv_lhs => rw [hs_split]
            exact typeLT_union_of_lt fun x hx y hy => hS₀_lt_S₁ x hx.2 y hy.2
          have hs₁_lt : typeLT (↑(s ∩ S₁) : Type _) < ω ^ (b : Ordinal) * (k₁' : Ordinal) := by
            have h1 : ω ^ (b : Ordinal) + typeLT (↑(s ∩ S₁) : Type _) <
                ω ^ (b : Ordinal) + ω ^ (b : Ordinal) * (k₁' : Ordinal) := by
              rw [← mul_natCast_succ]
              exact lt_of_le_of_lt (add_le_add hs₀_ge le_rfl) (hs_eq ▸ hs')
            exact (add_lt_add_iff_left _).mp h1
          have ht₁_lt : typeLT (↑(t ∩ S₁) : Type _) < ω ^ (b : Ordinal) * ((k₂' + 1 : ℕ) : Ordinal) :=
            lt_of_le_of_lt (Ordinal.type_le_iff'.mpr ⟨⟨⟨fun x => ⟨x.1, x.2.1⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩⟩) ht'
          have hS₁_lt := ihn (k₁' + (k₂' + 1)) (by omega) k₁' (k₂' + 1) rfl (s ∩ S₁) (t ∩ S₁) hs₁_lt ht₁_lt
          rw [← hS₁_union] at hS₁_lt
          have htot_lt : typeLT (↑(s ∪ t) : Type _) <
              ω ^ (b : Ordinal) * (((k₁' + 1) + (k₂' + 1) : ℕ) : Ordinal) := by
            rw [htot_eq]
            have hnat : (k₁' + 1) + (k₂' + 1) = (k₁' + (k₂' + 1)) + 1 := by omega
            rw [hnat, mul_natCast_succ]
            exact (add_lt_add_iff_left _).mpr hS₁_lt
          exact not_lt_of_ge hge' htot_lt
        · -- Symmetric case: `t ∩ S₀` absorbs one copy of `ω ^ b`.
          have ht_eq : typeLT (↑t : Type _) =
              typeLT (↑(t ∩ S₀) : Type _) + typeLT (↑(t ∩ S₁) : Type _) := by
            conv_lhs => rw [ht_split]
            exact typeLT_union_of_lt fun x hx y hy => hS₀_lt_S₁ x hx.2 y hy.2
          have ht₁_lt : typeLT (↑(t ∩ S₁) : Type _) < ω ^ (b : Ordinal) * (k₂' : Ordinal) := by
            have h1 : ω ^ (b : Ordinal) + typeLT (↑(t ∩ S₁) : Type _) <
                ω ^ (b : Ordinal) + ω ^ (b : Ordinal) * (k₂' : Ordinal) := by
              rw [← mul_natCast_succ]
              exact lt_of_le_of_lt (add_le_add ht₀_ge le_rfl) (ht_eq ▸ ht')
            exact (add_lt_add_iff_left _).mp h1
          have hs₁_lt : typeLT (↑(s ∩ S₁) : Type _) < ω ^ (b : Ordinal) * ((k₁' + 1 : ℕ) : Ordinal) :=
            lt_of_le_of_lt (Ordinal.type_le_iff'.mpr ⟨⟨⟨fun x => ⟨x.1, x.2.1⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩⟩) hs'
          have hS₁_lt := ihn ((k₁' + 1) + k₂') (by omega) (k₁' + 1) k₂' rfl (s ∩ S₁) (t ∩ S₁) hs₁_lt ht₁_lt
          rw [← hS₁_union] at hS₁_lt
          have htot_lt : typeLT (↑(s ∪ t) : Type _) <
              ω ^ (b : Ordinal) * (((k₁' + 1) + (k₂' + 1) : ℕ) : Ordinal) := by
            rw [htot_eq]
            have hnat : (k₁' + 1) + (k₂' + 1) = ((k₁' + 1) + k₂') + 1 := by omega
            rw [hnat, mul_natCast_succ]
            exact (add_lt_add_iff_left _).mpr hS₁_lt
          exact not_lt_of_ge hge' htot_lt
    have hfin := hmul (k₁ + k₂) k₁ k₂ rfl s t hk₁ hk₂
    have heq : ω ^ ((b + 1 : ℕ) : Ordinal) = ω ^ (b : Ordinal) * ω := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
    rw [heq]
    exact lt_trans hfin (mul_lt_mul_of_pos_left
      (Ordinal.natCast_lt_omega0 (k₁ + k₂)) (Ordinal.opow_pos _ Ordinal.omega0_pos))

/-- Finite indexed union of sets of order type `< ω ^ b` has order type `< ω ^ b`. -/
lemma typeLT_biUnion_lt_omega0_opow {ι α : Type*} [LinearOrder α] [WellFoundedLT α]
    (b : ℕ) (I : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ I, typeLT (↑(f i) : Type _) < ω ^ (b : Ordinal)) :
    typeLT (↑(⋃ i ∈ I, f i) : Type _) < ω ^ (b : Ordinal) := by
  induction I using Finset.induction_on with
  | empty =>
    have heq : (⋃ i ∈ (∅ : Finset ι), f i) = ∅ := by simp
    rw [heq]
    have h0 : typeLT (↑(∅ : Set α) : Type _) = 0 := Ordinal.type_eq_zero_of_empty _
    rw [h0]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  | @insert a I ha ih =>
    have heq : (⋃ i ∈ insert a I, f i) = f a ∪ (⋃ i ∈ I, f i) := by
      ext x; simp
    rw [heq]
    exact typeLT_union_lt_omega0_opow b _ _ (hf a (Finset.mem_insert_self a I))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- For `1 ≤ b`, every closed initial segment `{y | y ≤ x}` of `(ω ^ b).ToType`
has order type `< ω ^ b`. -/
lemma typeLT_Iic_lt_omega0_opow {b : ℕ} (hb : 1 ≤ b) (x : (ω ^ (b : Ordinal.{0})).ToType) :
    typeLT (↑({y : (ω ^ (b : Ordinal.{0})).ToType | y ≤ x}) : Type 0) < ω ^ (b : Ordinal.{0}) := by
  have heq : {y : (ω ^ (b : Ordinal.{0})).ToType | y ≤ x} = {y | y < x} ∪ {x} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, le_iff_lt_or_eq]
  rw [heq]
  apply typeLT_union_lt_omega0_opow b
  · have hlt : Ordinal.typein ((· < ·) : (ω ^ (b : Ordinal.{0})).ToType → _ → Prop) x <
        typeLT (ω ^ (b : Ordinal.{0})).ToType :=
      Ordinal.typein_lt_type (· < ·) x
    rw [Ordinal.type_toType] at hlt
    exact hlt
  · have h1 : typeLT (↑({x} : Set (ω ^ (b : Ordinal.{0})).ToType) : Type 0) = 1 := by
      let e : (↑({x} : Set (ω ^ (b : Ordinal.{0})).ToType) : Type 0) ≃o Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => ⟨x, rfl⟩
          left_inv := fun ⟨y, hy⟩ => Subtype.ext (Set.mem_singleton_iff.mp hy).symm
          right_inv := fun i => (Fin.eq_zero i).symm
          map_rel_iff' := by
            intro ⟨y, hy⟩ ⟨z, hz⟩
            simp only [Set.mem_singleton_iff] at hy hz
            subst hy; subst hz; simp }
      rw [Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩, Ordinal.type_fin]
      simp
    rw [h1]
    have h1lt : (1 : Ordinal.{0}) < ω ^ (b : Ordinal.{0}) := by
      rw [Ordinal.one_lt_opow]
      exact ⟨Ordinal.one_lt_omega0, by exact_mod_cast (by omega : b ≠ 0)⟩
    exact h1lt

/-- `(ω ^ a).ToType` is countable for every `a : ℕ`. -/
lemma countable_toType_omega0_opow (a : ℕ) : Countable (ω ^ (a : Ordinal.{0})).ToType := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
  induction a with
  | zero =>
    simp [Cardinal.one_le_aleph0]
  | succ a ih =>
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one,
      Ordinal.card_mul, Ordinal.card_omega0]
    exact (mul_le_mul' ih le_rfl).trans (by simp)

/-! ### Dovetailing Independent Set Lemma -/

/-- **Independent Set Lemma**: If `1 ≤ b` and `1 ≤ a`, and `G` is a simple graph on
`(ω ^ (a - 1)).ToType ×ₗ (ω ^ b).ToType` (whose order type is `ω ^ (b + (a - 1))`)
such that every vertex has neighborhood of order type `< ω ^ b`, then `G` has an
independent set `I` of order type `ω ^ a`. -/
lemma independent_of_bounded_deg {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G : SimpleGraph ((ω ^ ((a - 1 : ℕ) : Ordinal.{0})).ToType ×ₗ (ω ^ (b : Ordinal.{0})).ToType))
    (hdeg : ∀ x, typeLT (↑({y | G.Adj x y}) : Type 0) < ω ^ (b : Ordinal.{0})) :
    ∃ I : Set ((ω ^ ((a - 1 : ℕ) : Ordinal.{0})).ToType ×ₗ (ω ^ (b : Ordinal.{0})).ToType),
      G.IsIndepSet I ∧ typeLT (↑I : Type 0) = ω ^ (a : Ordinal.{0}) := by
  let A := (ω ^ ((a - 1 : ℕ) : Ordinal.{0})).ToType
  let B := (ω ^ (b : Ordinal.{0})).ToType
  have : Countable A := countable_toType_omega0_opow (a - 1)
  have : Nonempty A := by
    rw [← not_isEmpty_iff, ← Ordinal.type_eq_zero_iff_isEmpty (r := (· < ·)), Ordinal.type_toType]
    exact ne_of_gt (Ordinal.opow_pos _ Ordinal.omega0_pos)
  obtain ⟨f, hf⟩ := exists_surjective_nat A
  let p : ℕ → A := fun t => f (Nat.unpair t).1
  have hp_inf : ∀ ξ : A, {t : ℕ | p t = ξ}.Infinite := by
    intro ξ
    obtain ⟨k, rfl⟩ := hf ξ
    refine Set.infinite_of_injective_forall_mem
      (f := fun j => Nat.pair k j)
      (fun j₁ j₂ h => by
        have := congrArg (fun n => (Nat.unpair n).2) h
        simpa [Nat.unpair_pair] using this)
      (fun j => by simp [p, Nat.unpair_pair])
  -- Helper: given a finite history `hist : Fin t → B`, pick `y : B` avoiding all
  -- previous neighborhoods and strictly above all previous picks in block `p t`.
  have hex_next : ∀ (t : ℕ) (hist : Fin t → B),
      ∃ y : B, ∀ s : Fin t,
        ¬ G.Adj (toLex (p s.1, hist s)) (toLex (p t, y)) ∧
        (p s.1 = p t → hist s < y) := by
    intro t hist
    let F : Fin t → Set B := fun s =>
      {y : B | G.Adj (toLex (p s.1, hist s)) (toLex (p t, y))} ∪
      (if p s.1 = p t then {y : B | y ≤ hist s} else ∅)
    have hF : ∀ s ∈ (Finset.univ : Finset (Fin t)),
        typeLT (↑(F s) : Type 0) < ω ^ (b : Ordinal.{0}) := by
      intro s _
      apply typeLT_union_lt_omega0_opow b
      · let emb : (↑({y : B | G.Adj (toLex (p s.1, hist s)) (toLex (p t, y))}) : Type 0) ↪o
            (↑({z : A ×ₗ B | G.Adj (toLex (p s.1, hist s)) z}) : Type 0) :=
          { toFun := fun y => ⟨toLex (p t, y.1), y.2⟩
            inj' := fun y₁ y₂ h => by
              have := congrArg (fun z => (ofLex z.1).2) h
              exact Subtype.ext this
            map_rel_iff' := by
              intro y₁ y₂
              show toLex (p t, y₁.1) ≤ toLex (p t, y₂.1) ↔ y₁.1 ≤ y₂.1
              simp [Prod.Lex.le_iff] }
        exact lt_of_le_of_lt (typeLT_le_of_orderEmbedding emb) (hdeg _)
      · by_cases hpeq : p s.1 = p t
        · have hif : (if p s.1 = p t then {y : B | y ≤ hist s} else ∅) = {y : B | y ≤ hist s} := by
            simp [hpeq]
          rw [hif]
          exact typeLT_Iic_lt_omega0_opow hb (hist s)
        · have hif : (if p s.1 = p t then {y : B | y ≤ hist s} else ∅) = ∅ := by
            simp [hpeq]
          rw [hif]
          have h0 : typeLT (↑(∅ : Set B) : Type 0) = 0 := Ordinal.type_eq_zero_of_empty _
          rw [h0]
          exact Ordinal.opow_pos _ Ordinal.omega0_pos
    have hU : typeLT (↑(⋃ s ∈ (Finset.univ : Finset (Fin t)), F s) : Type 0) <
        ω ^ (b : Ordinal.{0}) :=
      typeLT_biUnion_lt_omega0_opow b Finset.univ F hF
    have hne : (Set.univ \ (⋃ s ∈ (Finset.univ : Finset (Fin t)), F s)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have heq : (⋃ s ∈ (Finset.univ : Finset (Fin t)), F s) = Set.univ :=
        Set.eq_univ_of_univ_subset hempty
      rw [heq] at hU
      have huniv : typeLT (↑(Set.univ : Set B) : Type 0) = typeLT B :=
        Ordinal.type_eq.mpr ⟨RelIso.ofSurjective
          ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
          (fun y => ⟨⟨y, trivial⟩, rfl⟩)⟩
      rw [huniv, Ordinal.type_toType] at hU
      exact lt_irrefl _ hU
    obtain ⟨y, _, hy⟩ := hne
    refine ⟨y, fun s => ?_⟩
    have hys : y ∉ F s := fun h => hy (Set.mem_biUnion (Finset.mem_univ s) h)
    have h1 : ¬ G.Adj (toLex (p s.1, hist s)) (toLex (p t, y)) :=
      fun h => hys (Or.inl h)
    have h2 : p s.1 = p t → hist s < y := fun heq => by
      by_contra hle
      have hle' : y ≤ hist s := le_of_not_gt hle
      apply hys
      right
      simp [heq, hle']
    exact ⟨h1, h2⟩
  -- Construct `v : ℕ → B` by strong recursion on `ℕ`.
  let v : ℕ → B := WellFounded.fix Nat.lt_wfRel.wf fun t rec =>
    Classical.choose (hex_next t fun s => rec s.1 s.2)
  have hv_spec : ∀ (t : ℕ) (s : ℕ) (hst : s < t),
      ¬ G.Adj (toLex (p s, v s)) (toLex (p t, v t)) ∧ (p s = p t → v s < v t) := by
    intro t s hst
    have hspec := Classical.choose_spec (hex_next t fun s : Fin t => v s.1)
    have hv_eq : v t = Classical.choose (hex_next t fun s : Fin t => v s.1) := by
      simp only [v]
      rw [WellFounded.fix_eq]
    rw [hv_eq]
    exact hspec ⟨s, hst⟩
  let I : Set (A ×ₗ B) := Set.range fun t => toLex (p t, v t)
  refine ⟨I, ?_, ?_⟩
  · -- `G.IsIndepSet I`
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact (hv_spec t s hst).1
    · exact absurd rfl hne
    · exact fun hadj => (hv_spec s t hts).1 hadj.symm
  · -- `typeLT I = ω ^ a` via `OrderIso (A ×ₗ ℕ ≃o I)`
    let enumBlock (ξ : A) (j : ℕ) : ℕ := Nat.nth (fun t => p t = ξ) j
    have henum_mem : ∀ ξ j, p (enumBlock ξ j) = ξ := fun ξ j =>
      Nat.nth_mem_of_infinite (hp_inf ξ) j
    have henum_strictMono : ∀ ξ, StrictMono (enumBlock ξ) := fun ξ =>
      Nat.nth_strictMono (hp_inf ξ)
    let toI : (A ×ₗ ℕ) → I := fun z =>
      ⟨toLex ((ofLex z).1, v (enumBlock (ofLex z).1 (ofLex z).2)),
        ⟨enumBlock (ofLex z).1 (ofLex z).2, by dsimp only; rw [henum_mem]⟩⟩
    have hstrict : StrictMono toI := by
      intro z₁ z₂ hlt
      rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl h1)
      · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, ?_⟩)
        change v (enumBlock (ofLex z₁).1 (ofLex z₁).2) < v (enumBlock (ofLex z₂).1 (ofLex z₂).2)
        rw [h1]
        have ht_lt : enumBlock (ofLex z₂).1 (ofLex z₁).2 < enumBlock (ofLex z₂).1 (ofLex z₂).2 :=
          henum_strictMono _ h2
        exact (hv_spec _ _ ht_lt).2 (by rw [henum_mem, henum_mem])
    have hsurj : Function.Surjective toI := by
      rintro ⟨_, ⟨t, rfl⟩⟩
      let ξ := p t
      have ht : t ∈ {u : ℕ | p u = ξ} := rfl
      let j := Nat.count (fun u => p u = ξ) t
      have hj : enumBlock ξ j = t := Nat.nth_count ht
      refine ⟨toLex (ξ, j), Subtype.ext ?_⟩
      change toLex (ξ, v (enumBlock ξ j)) = toLex (p t, v t)
      rw [hj]
    let e : (A ×ₗ ℕ) ≃o I := StrictMono.orderIsoOfSurjective toI hstrict hsurj
    rw [← Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩, Ordinal.type_lt_prod_lex,
      Ordinal.type_nat_lt, Ordinal.type_toType]
    have h1 : (ω : Ordinal.{0}) * ω ^ ((a - 1 : ℕ) : Ordinal.{0}) = ω ^ (a : Ordinal.{0}) := by
      nth_rw 1 [← Ordinal.opow_one ω]
      rw [← Ordinal.opow_add]
      congr 1
      norm_cast
      omega
    exact h1

/-! ### Finite-Exponent Erdős–Milner Theorem -/

/-- **Finite-Exponent Erdős–Milner Theorem**:
For all `n ≥ 1` and `m ≥ 1`, any 2-coloring `(red, blue)` of the complete graph on
`ω ^ (1 + (n - 1) * (m - 1))` contains either a red clique of order type `ω ^ n`
or a blue `m`-clique (represented as a `Fin m`-indexed injective map). -/
theorem finite_erdos_milner (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℕ, 1 ≤ m →
      ∀ (red blue : SimpleGraph (ω ^ ((1 + (n - 1) * (m - 1) : ℕ) : Ordinal.{0})).ToType),
        IsCompl red blue →
        (∃ s : Set _, red.IsClique s ∧ typeLT (↑s : Type 0) = ω ^ (n : Ordinal.{0})) ∨
        (∃ f : Fin m → _, Function.Injective f ∧ ∀ i j, i ≠ j → blue.Adj (f i) (f j)) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ red blue hcompl
    rcases m with _ | m'
    · -- `m + 1 = 1`: pick any vertex for a blue 1-clique!
      right
      have hne : Nonempty (ω ^ ((1 + (n - 1) * 0 : ℕ) : Ordinal.{0})).ToType := by
        rw [← not_isEmpty_iff, ← Ordinal.type_eq_zero_iff_isEmpty (r := (· < ·)), Ordinal.type_toType]
        exact ne_of_gt (Ordinal.opow_pos _ Ordinal.omega0_pos)
      obtain ⟨x₀⟩ := hne
      exact ⟨fun _ => x₀,
        fun i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm,
        fun i j h => absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) h⟩
    -- Now `m = m' + 1 ≥ 1`, so `m + 1 = m' + 2 ≥ 2`.
    let b := 1 + (n - 1) * m'
    have hb : 1 ≤ b := by omega
    -- Check if some vertex `x` has blue-neighborhood of order type `≥ ω ^ b`.
    by_cases hbig : ∃ x, ω ^ (b : Ordinal.{0}) ≤ typeLT (↑({y | blue.Adj x y}) : Type 0)
    · obtain ⟨x, hx⟩ := hbig
      -- Embed `(ω ^ b).ToType` order-preservingly into `{y | blue.Adj x y}`.
      have htype_le : typeLT (ω ^ (b : Ordinal.{0})).ToType ≤
          typeLT (↑({y | blue.Adj x y}) : Type 0) := by
        rw [Ordinal.type_toType]; exact hx
      obtain ⟨emb⟩ := Ordinal.type_le_iff'.mp htype_le
      let g : (ω ^ (b : Ordinal.{0})).ToType ↪o
          (ω ^ ((1 + (n - 1) * (m' + 1) : ℕ) : Ordinal.{0})).ToType :=
        { toFun := fun z => (emb z).1
          inj' := fun z₁ z₂ h => emb.injective (Subtype.ext h)
          map_rel_iff' := by
            intro z₁ z₂
            have hlt : ∀ u v, u < v ↔ emb u < emb v := fun u v => emb.map_rel_iff.symm
            constructor
            · intro hle
              by_contra hnot
              have hgt : z₂ < z₁ := lt_of_not_ge hnot
              have hgt' : (emb z₂).1 < (emb z₁).1 := (hlt z₂ z₁).mp hgt
              exact not_lt_of_ge hle hgt'
            · intro hle
              rcases eq_or_lt_of_le hle with rfl | hlt'
              · exact le_rfl
              · exact le_of_lt ((hlt z₁ z₂).mp hlt') }
      let red' : SimpleGraph (ω ^ (b : Ordinal.{0})).ToType := red.comap g
      let blue' : SimpleGraph (ω ^ (b : Ordinal.{0})).ToType := blue.comap g
      have hcompl' : IsCompl red' blue' := by
        constructor
        · rw [disjoint_iff]
          ext u v
          simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
          intro hr hb'
          have hbot : (red ⊓ blue).Adj (g u) (g v) := ⟨hr, hb'⟩
          rw [hcompl.disjoint.eq_bot] at hbot
          exact hbot
        · rw [codisjoint_iff]
          ext u v
          simp only [SimpleGraph.sup_adj, SimpleGraph.top_adj]
          constructor
          · rintro (hr | hb') heq
            · subst heq; exact red.loopless.irrefl (g u) hr
            · subst heq; exact blue.loopless.irrefl (g u) hb'
          · intro huv
            have hne : g u ≠ g v := fun h => huv (g.injective h)
            have htop : (red ⊔ blue).Adj (g u) (g v) := by
              rw [hcompl.codisjoint.eq_top]; exact hne
            exact htop
      rcases ih (by omega) red' blue' hcompl' with ⟨s, hs_clq, hs_type⟩ | ⟨f, hf_inj, hf_clq⟩
      · left
        refine ⟨g '' s, ?_, ?_⟩
        · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
          exact hs_clq hu hv (fun h => hne (congrArg g h))
        · let e : (↑s : Type 0) ≃o (↑(g '' s) : Type 0) :=
            { toFun := fun u => ⟨g u.1, ⟨u.1, u.2, rfl⟩⟩
              invFun := fun v => ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
              left_inv := fun u =>
                Subtype.ext (g.injective (Classical.choose_spec (⟨u.1, u.2, rfl⟩ : g u.1 ∈ g '' s)).2)
              right_inv := fun v => Subtype.ext (Classical.choose_spec v.2).2
              map_rel_iff' := by intro u v; exact g.map_rel_iff }
          rw [← Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩, hs_type]
      · right
        let f' : Fin (m' + 2) → _ := Fin.cases x (fun i => g (f i))
        have hbx : ∀ i, blue.Adj x (g (f i)) := fun i => (emb (f i)).2
        refine ⟨f', ?_, ?_⟩
        · intro i j
          revert j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun _ => rfl) (fun j' h => ?_)
            have : x = g (f j') := h
            exact absurd (this ▸ hbx j') (blue.loopless.irrefl x)
          · refine Fin.cases (fun h => ?_) (fun j' h => ?_)
            · have : g (f i') = x := h
              exact absurd (this.symm ▸ hbx i') (blue.loopless.irrefl x)
            · exact congrArg Fin.succ (hf_inj (g.injective h))
        · intro i j
          revert j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => hbx j')
          · refine Fin.cases (fun _ => (hbx i').symm) (fun j' h => ?_)
            exact hf_clq i' j' (fun h' => h (congrArg Fin.succ h'))
    · -- Every vertex has blue-neighborhood of order type `< ω ^ b`.
      push Not at hbig
      left
      have hexp : (ω ^ ((1 + (n - 1) * (m' + 1) : ℕ) : Ordinal.{0})) =
          ω ^ (b : Ordinal.{0}) * ω ^ ((n - 1 : ℕ) : Ordinal.{0}) := by
        rw [← Ordinal.opow_add]
        congr 1
        norm_cast
        dsimp only [b]
        rw [Nat.mul_succ]
        omega
      have htype_eq : typeLT ((ω ^ ((n - 1 : ℕ) : Ordinal.{0})).ToType ×ₗ (ω ^ (b : Ordinal.{0})).ToType) =
          typeLT (ω ^ ((1 + (n - 1) * (m' + 1) : ℕ) : Ordinal.{0})).ToType := by
        rw [Ordinal.type_lt_prod_lex, Ordinal.type_toType, Ordinal.type_toType,
          Ordinal.type_toType, hexp]
      obtain ⟨iso⟩ := Ordinal.type_eq.mp htype_eq
      let e : ((ω ^ ((n - 1 : ℕ) : Ordinal.{0})).ToType ×ₗ (ω ^ (b : Ordinal.{0})).ToType) ≃o
          (ω ^ ((1 + (n - 1) * (m' + 1) : ℕ) : Ordinal.{0})).ToType :=
        OrderIso.ofRelIsoLT iso
      let G := blue.comap e
      have hdeg : ∀ z, typeLT (↑({w | G.Adj z w}) : Type 0) < ω ^ (b : Ordinal.{0}) := by
        intro z
        let isoN : (↑({w | G.Adj z w}) : Type 0) ≃o (↑({y | blue.Adj (e z) y}) : Type 0) :=
          { toFun := fun w => ⟨e w.1, w.2⟩
            invFun := fun y => ⟨e.symm y.1, by
              change blue.Adj (e z) (e (e.symm y.1))
              rw [e.apply_symm_apply]
              exact y.2⟩
            left_inv := fun w => Subtype.ext (e.symm_apply_apply w.1)
            right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
            map_rel_iff' := by intro w₁ w₂; exact e.map_rel_iff }
        rw [Ordinal.type_eq.mpr ⟨isoN.toRelIsoLT⟩]
        exact hbig (e z)
      obtain ⟨I, hI_indep, hI_type⟩ := independent_of_bounded_deg hn hb G hdeg
      refine ⟨e '' I, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
        have huv : u ≠ v := fun h => hne (congrArg e h)
        have hnotblue : ¬ blue.Adj (e u) (e v) := hI_indep hu hv huv
        have htop : (red ⊔ blue).Adj (e u) (e v) := by
          rw [hcompl.codisjoint.eq_top]; exact hne
        exact htop.resolve_right hnotblue
      · let eI : (↑I : Type 0) ≃o (↑(e '' I) : Type 0) :=
          { toFun := fun u => ⟨e u.1, ⟨u.1, u.2, rfl⟩⟩
            invFun := fun v => ⟨e.symm v.1, by
              obtain ⟨u, hu, hvu⟩ := v.2
              have : e.symm v.1 = u := by rw [← hvu, e.symm_apply_apply]
              rwa [this]⟩
            left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
            right_inv := fun v => Subtype.ext (e.apply_symm_apply v.1)
            map_rel_iff' := by intro u v; exact e.map_rel_iff }
        rw [← Ordinal.type_eq.mpr ⟨eI.toRelIsoLT⟩, hI_type]

end Erdos590Larson
