module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.Order.Prod.Lex.Basic
public import Erdos590Larson.NashWilliams
public import Erdos590Larson.FiniteEM
public import Erdos590Larson.InteractionScheme
public import Erdos590Larson.LarsonLemmas
public import Erdos590Larson.LarsonLemma38

@[expose] public section

/-!
# Erdős Problem 590 (Finite Cardinal Variant — Milner / Larson Theorem)

Formal proof of `Erdos590.erdos_590.variants.finite_cardinal`:
$$\omega^\omega \to (\omega^\omega, m)^2 \quad \text{for every } m \in \mathbb{N}.$$

Reference:
- J. A. Larson, *A short proof of a partition theorem for the ordinal $\omega^\omega$*,
  Annals of Mathematical Logic 6 (1973/74), 129–145.
- Upstream: https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/590.lean
-/

open Cardinal Ordinal

universe u

/--
This proposition asserts the ordinal Ramsey property `α → (β, c)²`.

It states that for any 2-coloring of the complete graph on the ordinal `α`,
one of the following must hold:
* There is a red clique which is order-isomorphic to `β`.
* There is a blue clique of cardinality `c`.
-/
def OrdinalCardinalRamsey (α β : Ordinal.{u}) (c : Cardinal.{u}) : Prop :=
  -- For any 2-coloring of `α`,
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    -- either there is a red `K_β`
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    -- or there is a blue `K_c`.
    ∃ s, blue.IsClique s ∧ #s = c

namespace Erdos590Larson

open Set

/-! ### Concrete well-ordered model `WW` of `ω ^ ω` -/

/-- Strictly increasing finite lists of natural numbers, ordered by length-lexicographic order. -/
structure WW where
  val : List ℕ
  pw : val.Pairwise (· < ·)

@[ext]
lemma WW.ext {a b : WW} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [WW.mk.injEq]; exact h

/-- Length-lexicographic strict order on `WW`. -/
def wwLT (a b : WW) : Prop :=
  a.val.length < b.val.length ∨ (a.val.length = b.val.length ∧ List.Lex (· < ·) a.val b.val)

private lemma list_lex_irrefl : ∀ l : List ℕ, ¬ List.Lex (· < ·) l l
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | rel hab => exact lt_irrefl _ hab
    | cons h' => exact list_lex_irrefl l h'

private lemma list_lex_trans :
    ∀ {l₁ l₂ l₃ : List ℕ}, List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ → List.Lex (· < ·) l₁ l₃
  | _, _, _, List.Lex.nil, List.Lex.rel _ => List.Lex.nil
  | _, _, _, List.Lex.nil, List.Lex.cons _ => List.Lex.nil
  | _, _, _, List.Lex.rel hab, List.Lex.rel hbc => List.Lex.rel (lt_trans hab hbc)
  | _, _, _, List.Lex.rel hab, List.Lex.cons _ => List.Lex.rel hab
  | _, _, _, List.Lex.cons _, List.Lex.rel hbc => List.Lex.rel hbc
  | _, _, _, List.Lex.cons h₁, List.Lex.cons h₂ => List.Lex.cons (list_lex_trans h₁ h₂)

private lemma list_lex_trichotomy :
    ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
      List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁
  | [], [], _ => Or.inr (Or.inl rfl)
  | a :: l₁, b :: l₂, hlen => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (List.Lex.rel hab)
    · rcases list_lex_trichotomy l₁ l₂ (by simpa using hlen) with h | rfl | h
      · exact Or.inl (List.Lex.cons h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.Lex.cons h))
    · exact Or.inr (Or.inr (List.Lex.rel hba))

noncomputable instance : LinearOrder WW where
  lt := wwLT
  le a b := wwLT a b ∨ a = b
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · left
        rcases hab with h1 | ⟨hl1, hx1⟩ <;> rcases hbc with h2 | ⟨hl2, hx2⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨hl1.trans hl2, list_lex_trans hx1 hx2⟩
      · exact Or.inl hab
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with hab | rfl
    · rcases hba with hba | rfl
      · exfalso
        rcases hab with h1 | ⟨hl1, hx1⟩ <;> rcases hba with h2 | ⟨hl2, hx2⟩
        · omega
        · omega
        · omega
        · exact list_lex_irrefl _ (list_lex_trans hx1 hx2)
      · rfl
    · rfl
  le_total a b := by
    rcases lt_trichotomy a.val.length b.val.length with hlt | heq | hgt
    · exact Or.inl (Or.inl (Or.inl hlt))
    · rcases list_lex_trichotomy a.val b.val heq with h | h | h
      · exact Or.inl (Or.inl (Or.inr ⟨heq, h⟩))
      · exact Or.inl (Or.inr (WW.ext h))
      · exact Or.inr (Or.inl (Or.inr ⟨heq.symm, h⟩))
    · exact Or.inr (Or.inl (Or.inl hgt))
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inl hab, ?_⟩
      rintro (hba | rfl)
      · rcases hab with h1 | ⟨hl1, hx1⟩ <;> rcases hba with h2 | ⟨hl2, hx2⟩ <;> try omega
        exact list_lex_irrefl _ (list_lex_trans hx1 hx2)
      · rcases hab with h1 | ⟨_, hx1⟩
        · omega
        · exact list_lex_irrefl _ hx1
    · rintro ⟨hab | rfl, hnot⟩
      · exact hab
      · exact absurd (Or.inr rfl) hnot
  toDecidableLE := Classical.decRel _

/-- `WW_n` is the subtype of `WW` consisting of lists of length `n`. -/
abbrev WWn (n : ℕ) := { x : WW // x.val.length = n }

private lemma wf_list_lex_fixed : ∀ n : ℕ, WellFounded (fun a b : WWn n => a < b) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a => Acc.intro a fun b hba => ?_⟩
    exfalso
    have ha : a.1.val = [] := List.eq_nil_of_length_eq_zero a.2
    have hb : b.1.val = [] := List.eq_nil_of_length_eq_zero b.2
    have : b = a := Subtype.ext (WW.ext (hb.trans ha.symm))
    exact (lt_irrefl a) (this ▸ hba)
  | succ n ih =>
    -- Map `a :: t ↦ (a, t)` into `Prod.Lex (<) (< on WWn n)`.
    let f : WWn (n + 1) → ℕ × WWn n := fun x =>
      match h : x.1.val with
      | [] => by exfalso; have := x.2; simp [h] at this
      | a :: t =>
        (a, ⟨⟨t, (List.pairwise_cons.mp (h ▸ x.1.pw)).2⟩, by
          have := x.2; simp [h] at this; exact this⟩)
    have hwf_prod : WellFounded (Prod.Lex (· < ·) (fun u v : WWn n => u < v)) :=
      WellFounded.prod_lex Nat.lt_wfRel.wf ih
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (fun u v : WWn n => u < v)) f) ?_
      (InvImage.wf f hwf_prod)
    intro x y hxy
    have hlex : List.Lex (· < ·) x.1.val y.1.val := by
      rcases hxy with hlt | ⟨_, hlex⟩
      · exfalso; rw [x.2, y.2] at hlt; exact lt_irrefl _ hlt
      · exact hlex
    cases hx : x.1.val with
    | nil => exfalso; have := x.2; simp [hx] at this
    | cons ax tx =>
      cases hy : y.1.val with
      | nil => exfalso; have := y.2; simp [hy] at this
      | cons ay ty =>
        rw [hx, hy] at hlex
        change Prod.Lex (· < ·) (fun u v : WWn n => u < v) (f x) (f y)
        have hfx : f x = (ax, ⟨⟨tx, (List.pairwise_cons.mp (hx ▸ x.1.pw)).2⟩, by
            have := x.2; simp [hx] at this; exact this⟩) := by
          dsimp only [f]; split
          · exfalso; simp_all
          · rename_i a' t' heq
            have h1 : a' = ax := (List.cons.inj (heq.symm.trans hx)).1
            have h2 : t' = tx := (List.cons.inj (heq.symm.trans hx)).2
            subst h1; subst h2; rfl
        have hfy : f y = (ay, ⟨⟨ty, (List.pairwise_cons.mp (hy ▸ y.1.pw)).2⟩, by
            have := y.2; simp [hy] at this; exact this⟩) := by
          dsimp only [f]; split
          · exfalso; simp_all
          · rename_i a' t' heq
            have h1 : a' = ay := (List.cons.inj (heq.symm.trans hy)).1
            have h2 : t' = ty := (List.cons.inj (heq.symm.trans hy)).2
            subst h1; subst h2; rfl
        rw [hfx, hfy]
        cases hlex with
        | rel hab => exact Prod.Lex.left _ _ hab
        | cons ht =>
          refine Prod.Lex.right _ (Or.inr ⟨?_, ht⟩)
          have h1 := x.2; have h2 := y.2; simp only [hx, hy, List.length_cons] at h1 h2
          dsimp only; omega

instance : WellFoundedLT WW :=
  ⟨fun x => by
    -- Strong induction on `x.val.length`, then `wf_list_lex_fixed`.
    induction hn : x.val.length using Nat.strong_induction_on generalizing x with
    | ind n ihn =>
      have hacc_n : Acc (fun a b : WWn n => a < b) ⟨x, hn⟩ :=
        (wf_list_lex_fixed n).apply ⟨x, hn⟩
      -- Convert `Acc` on `WWn n` to `Acc` on `WW`.
      have hlift : ∀ (u : WWn n), Acc (fun a b : WWn n => a < b) u → Acc (· < ·) u.1 := by
        intro u hu
        induction hu with
        | intro u _ ihu =>
          refine Acc.intro u.1 fun y hy => ?_
          rcases hy with hlt | ⟨heq, hlex⟩
          · exact ihn y.val.length (u.2 ▸ hlt) y rfl
          · exact ihu ⟨y, heq.trans u.2⟩ (Or.inr ⟨heq, hlex⟩)
      exact hlift ⟨x, hn⟩ hacc_n⟩

private def wwnSuccToFun (n : ℕ) (x : WWn (n + 1)) : ℕ × WWn n :=
  match h : x.1.val with
  | [] => by exfalso; have := x.2; simp [h] at this
  | a :: t =>
    have hpw := List.pairwise_cons.mp (h ▸ x.1.pw)
    have hlen : t.length = n := by have := x.2; simp [h] at this; exact this
    (a, ⟨⟨t.map (· - (a + 1)), by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {u v} hu hv huv => ?_) hpw.2
      have hau : a < u := hpw.1 u hu
      have hav : a < v := hpw.1 v hv
      omega⟩, by simp [hlen]⟩)

private lemma wwnSuccToFun_cons {n : ℕ} {x : WWn (n + 1)} {a : ℕ} {t : List ℕ}
    (hx : x.1.val = a :: t) :
    (wwnSuccToFun n x).1 = a ∧ (wwnSuccToFun n x).2.1.val = t.map (· - (a + 1)) := by
  unfold wwnSuccToFun
  split
  · exfalso; simp_all
  · rename_i a' t' heq
    have h1 : a' = a := (List.cons.inj (heq.symm.trans hx)).1
    have h2 : t' = t := (List.cons.inj (heq.symm.trans hx)).2
    subst h1; subst h2; exact ⟨rfl, rfl⟩

/-- Order isomorphism `WWn (n + 1) ≃r Prod.Lex (< on ℕ) (< on WWn n)`. -/
private def wwnSuccRelIso (n : ℕ) :
    ((· < ·) : WWn (n + 1) → WWn (n + 1) → Prop) ≃r
      Prod.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : WWn n → WWn n → Prop) where
  toFun := wwnSuccToFun n
  invFun p :=
    ⟨⟨p.1 :: p.2.1.val.map (· + (p.1 + 1)), by
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [List.mem_map] at hy
        obtain ⟨z, _, rfl⟩ := hy; omega
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {u v} huv => by omega) p.2.1.pw⟩, by
      simp [p.2.2]⟩
  left_inv x := by
    apply Subtype.ext; apply WW.ext
    cases hx : x.1.val with
    | nil => exfalso; have := x.2; simp [hx] at this
    | cons a t =>
      have hpw := List.pairwise_cons.mp (hx ▸ x.1.pw)
      have ⟨h1, h2⟩ := wwnSuccToFun_cons hx
      dsimp only
      rw [h1, h2, List.map_map]
      simp only [List.cons.injEq, true_and]
      conv_rhs => rw [← List.map_id t]
      refine List.map_congr_left fun y hy => ?_
      have := hpw.1 y hy
      dsimp only [Function.comp_def, id_eq]; omega
  right_inv p := by
    rcases p with ⟨a, ⟨⟨t, hpw⟩, hlen⟩⟩
    have hpw_cons : (a :: t.map (· + (a + 1))).Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [List.mem_map] at hy
        obtain ⟨z, _, rfl⟩ := hy; omega
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {u v} huv => by omega) hpw
    let q : WWn (n + 1) := ⟨⟨a :: t.map (· + (a + 1)), hpw_cons⟩, by simp [hlen]⟩
    have ⟨h1, h2⟩ := wwnSuccToFun_cons (n := n) (x := q) rfl
    apply Prod.ext
    · exact h1
    · apply Subtype.ext; apply WW.ext
      dsimp only
      rw [h2, List.map_map]
      conv_rhs => rw [← List.map_id t]
      refine List.map_congr_left fun y _ => by dsimp only [Function.comp_def, id_eq]; omega
  map_rel_iff' := by
    intro x y
    cases hx : x.1.val with
    | nil => exfalso; have := x.2; simp [hx] at this
    | cons ax tx =>
      cases hy : y.1.val with
      | nil => exfalso; have := y.2; simp [hy] at this
      | cons ay ty =>
        have hpw_x := List.pairwise_cons.mp (hx ▸ x.1.pw)
        have hpw_y := List.pairwise_cons.mp (hy ▸ y.1.pw)
        have ⟨hx1, hx2⟩ := wwnSuccToFun_cons hx
        have ⟨hy1, hy2⟩ := wwnSuccToFun_cons hy
        have hlex_shift : ∀ (a : ℕ) (l₁ l₂ : List ℕ),
            (∀ u ∈ l₁, a < u) → (∀ v ∈ l₂, a < v) →
            (List.Lex (· < ·) (l₁.map (· - (a + 1))) (l₂.map (· - (a + 1))) ↔ List.Lex (· < ·) l₁ l₂) := by
          intro a l₁ l₂ hl₁ hl₂
          induction l₁ generalizing l₂ with
          | nil =>
            cases l₂ with
            | nil => simp
            | cons b l₂' => exact ⟨fun _ => List.Lex.nil, fun _ => List.Lex.nil⟩
          | cons u l₁' ih =>
            cases l₂ with
            | nil =>
              constructor <;> (intro h; cases h)
            | cons v l₂' =>
              have hau : a < u := hl₁ u List.mem_cons_self
              have hav : a < v := hl₂ v List.mem_cons_self
              simp only [List.map_cons]
              constructor
              · intro h
                generalize hu' : u - (a + 1) = u' at h
                generalize hv' : v - (a + 1) = v' at h
                cases h with
                | rel huv => exact List.Lex.rel (by omega)
                | cons h' =>
                  have heq_uv : u = v := by omega
                  subst heq_uv
                  exact List.Lex.cons ((ih l₂' (fun z hz => hl₁ z (List.mem_cons_of_mem _ hz))
                    (fun z hz => hl₂ z (List.mem_cons_of_mem _ hz))).mp h')
              · intro h
                cases h with
                | rel huv => exact List.Lex.rel (by omega)
                | cons h' =>
                  exact List.Lex.cons ((ih l₂' (fun z hz => hl₁ z (List.mem_cons_of_mem _ hz))
                    (fun z hz => hl₂ z (List.mem_cons_of_mem _ hz))).mpr h')
        constructor
        · intro h
          rcases Prod.lex_iff.mp h with hab | ⟨heq, hsub⟩
          · simp only [Equiv.coe_fn_mk] at hab
            rw [hx1, hy1] at hab
            exact Or.inr ⟨by rw [x.2, y.2], by rw [hx, hy]; exact List.Lex.rel hab⟩
          · simp only [Equiv.coe_fn_mk] at heq hsub
            rw [hx1, hy1] at heq; subst heq
            have hlex' : List.Lex (· < ·) (tx.map (· - (ax + 1))) (ty.map (· - (ax + 1))) := by
              rcases hsub with hlt | ⟨_, hlex⟩
              · rw [(wwnSuccToFun n x).2.2, (wwnSuccToFun n y).2.2] at hlt
                exact absurd hlt (lt_irrefl _)
              · rwa [hx2, hy2] at hlex
            have hlex := (hlex_shift ax tx ty hpw_x.1 hpw_y.1).mp hlex'
            exact Or.inr ⟨by rw [x.2, y.2], by rw [hx, hy]; exact List.Lex.cons hlex⟩
        · intro h
          have hlex : List.Lex (· < ·) (ax :: tx) (ay :: ty) := by
            rcases h with hlt | ⟨_, hlex⟩
            · rw [x.2, y.2] at hlt; exact absurd hlt (lt_irrefl _)
            · rw [← hx, ← hy]; exact hlex
          simp only [Equiv.coe_fn_mk]
          rw [Prod.lex_iff, hx1, hy1]
          cases hlex with
          | rel hab => exact Or.inl hab
          | cons ht =>
            refine Or.inr ⟨rfl, Or.inr ⟨by rw [(wwnSuccToFun n x).2.2, (wwnSuccToFun n y).2.2], ?_⟩⟩
            rw [hx2, hy2]
            exact (hlex_shift ax tx ty hpw_x.1 hpw_y.1).mpr ht

/-- `typeLT (WWn n) = ω ^ (n : Ordinal)`. -/
lemma typeLT_wwn (n : ℕ) : typeLT (WWn n) = (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Ordinal.opow_zero]
    have huniq : Unique (WWn 0) :=
      { default := ⟨⟨[], List.Pairwise.nil⟩, rfl⟩
        uniq := fun x => Subtype.ext (WW.ext (List.eq_nil_of_length_eq_zero x.2)) }
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      let x0 := Ordinal.enum ((· < ·) : WWn 0 → WWn 0 → Prop) ⟨0, zero_lt_one.trans hlt⟩
      let x1 := Ordinal.enum ((· < ·) : WWn 0 → WWn 0 → Prop) ⟨1, hlt⟩
      have h01 : x0 < x1 := Ordinal.enum_lt_enum.mpr (Subtype.mk_lt_mk.mpr zero_lt_one)
      rw [Subsingleton.elim x0 x1] at h01
      exact lt_irrefl _ h01
    · have hpos : (0 : Ordinal.{0}) < typeLT (WWn 0) :=
        pos_iff_ne_zero.mpr (Ordinal.type_ne_zero_iff_nonempty.mpr ⟨default⟩)
      rw [← zero_add (1 : Ordinal.{0}), ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt hpos
  | succ n ih =>
    rw [Nat.cast_succ, Ordinal.opow_add_one, ← ih]
    have heq : typeLT (WWn (n + 1)) =
        Ordinal.type (Prod.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : WWn n → WWn n → Prop)) :=
      Ordinal.type_eq.mpr ⟨wwnSuccRelIso n⟩
    rw [heq, Ordinal.type_prod_lex, Ordinal.type_nat_lt]

/-- `typeLT { x : WW | x.val.length ≤ n } < ω ^ (n + 1)`. -/
private lemma typeLT_ww_le_lt (n : ℕ) :
    typeLT ({ x : WW | x.val.length ≤ n } : Set WW) < (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
  induction n with
  | zero =>
    have heq : typeLT ({ x : WW | x.val.length ≤ 0 } : Set WW) = typeLT (WWn 0) := by
      refine Ordinal.type_eq.mpr ⟨⟨⟨fun x => ⟨x.1, Nat.eq_zero_of_le_zero x.2⟩,
        fun x => ⟨x.1, le_of_eq x.2⟩, fun _ => rfl, fun _ => rfl⟩, fun {_ _} => Iff.rfl⟩⟩
    rw [heq, typeLT_wwn 0, Nat.cast_zero, Ordinal.opow_zero, Nat.cast_one, Ordinal.opow_one]
    exact Ordinal.one_lt_omega0
  | succ n ih =>
    let S_le : Set WW := { x : WW | x.val.length ≤ n }
    let S_succ : Set WW := { x : WW | x.val.length ≤ n + 1 }
    have hiso : ((· < ·) : S_succ → S_succ → Prop) ≃r
        Sum.Lex ((· < ·) : S_le → S_le → Prop) ((· < ·) : WWn (n + 1) → WWn (n + 1) → Prop) :=
      { toFun := fun x =>
          if h : x.1.val.length ≤ n then Sum.inl ⟨x.1, h⟩
          else Sum.inr ⟨x.1, by have hx2 : x.1.val.length ≤ n + 1 := x.2; omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl x => ⟨x.1, by show x.1.val.length ≤ n + 1; have hx2 : x.1.val.length ≤ n := x.2; omega⟩
          | Sum.inr x => ⟨x.1, le_of_eq x.2⟩
        left_inv := fun x => by
          by_cases h : x.1.val.length ≤ n <;> simp [h]
        right_inv := fun s => by
          cases s with
          | inl x =>
            have hx2 : x.1.val.length ≤ n := x.2
            simp [hx2]
          | inr x =>
            have hnot : ¬ x.1.val.length ≤ n := by have hx2 : x.1.val.length = n + 1 := x.2; omega
            simp [hnot]
        map_rel_iff' := fun {a b} => by
          simp only [Equiv.coe_fn_mk]
          by_cases ha : a.1.val.length ≤ n <;> by_cases hb : b.1.val.length ≤ n
          · simp only [ha, hb, ↓reduceDIte]
            exact ⟨fun h => by cases h; assumption, fun h => Sum.Lex.inl h⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact ⟨fun _ => Or.inl (by have hb2 : b.1.val.length ≤ n + 1 := b.2; omega),
              fun _ => Sum.Lex.sep _ _⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact ⟨fun h => (by cases h), fun hlt => by rcases hlt with h1 | ⟨h2, _⟩ <;> omega⟩
          · simp only [ha, hb, ↓reduceDIte]
            exact ⟨fun h => by cases h; assumption, fun h => Sum.Lex.inr h⟩ }
    have htype : typeLT S_succ = typeLT S_le + typeLT (WWn (n + 1)) := by
      rw [← Ordinal.type_sum_lex]
      exact Ordinal.type_eq.mpr ⟨hiso⟩
    change typeLT S_succ < _
    rw [htype, typeLT_wwn (n + 1)]
    have hadd : typeLT S_le + (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0}) =
        (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0}) :=
      Ordinal.add_omega0_opow ih
    rw [hadd]
    exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (by exact_mod_cast Nat.lt_succ_self (n + 1))

/-- `typeLT WW = ω ^ ω`. -/
lemma typeLT_WW : typeLT WW = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
  apply le_antisymm
  · -- Show `typeLT WW ≤ ω ^ ω` by proving every element has `typein < ω ^ ω`.
    by_contra hlt; push Not at hlt
    let x : WW := Ordinal.enum (· < ·) ⟨(ω : Ordinal.{0}) ^ (ω : Ordinal.{0}), hlt⟩
    have hti : Ordinal.typein ((· < ·) : WW → WW → Prop) x = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) :=
      Ordinal.typein_enum _ _
    have hle : Ordinal.typein ((· < ·) : WW → WW → Prop) x ≤
        typeLT ({ y : WW | y.val.length ≤ x.val.length } : Set WW) := by
      rw [← Ordinal.type_Iio_lt, Ordinal.type_le_iff']
      refine ⟨⟨⟨fun (y : Set.Iio x) => ⟨y.1, by
        show y.1.val.length ≤ x.val.length
        have hy2 : y.1 < x := y.2
        rcases hy2 with h1 | ⟨h2, _⟩ <;> omega⟩,
        fun a b h => Subtype.ext (congrArg (Subtype.val : {y : WW | y.val.length ≤ x.val.length} → WW) h)⟩,
        Iff.rfl⟩⟩
    have hlt1 := typeLT_ww_le_lt x.val.length
    have hlt2 : (ω : Ordinal.{0}) ^ ((x.val.length + 1 : ℕ) : Ordinal.{0}) <
        (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Ordinal.natCast_lt_omega0 _)
    exact (lt_irrefl _) ((hti ▸ hle).trans_lt (hlt1.trans hlt2))
  · -- Show `ω ^ ω ≤ typeLT WW` via `WWn n ↪ WW`.
    rw [Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero Ordinal.isSuccLimit_omega0]
    intro a ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    rw [← typeLT_wwn n, Ordinal.type_le_iff']
    exact ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩

/-! ### Main Proof in `universe 0` via Larson (1973) -/

private lemma isCompl_comap {α β : Type*} {G H : SimpleGraph β} (h : IsCompl G H)
    {f : α → β} (hf : Function.Injective f) : IsCompl (G.comap f) (H.comap f) := by
  constructor
  · rw [disjoint_iff]
    ext a b
    simp only [SimpleGraph.inf_adj, SimpleGraph.comap_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro ha hb
    have : (G ⊓ H).Adj (f a) (f b) := ⟨ha, hb⟩
    rw [h.inf_eq_bot] at this
    exact this
  · rw [codisjoint_iff]
    ext a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    constructor
    · intro hab
      rcases hab with ha | hb
      · exact fun h' => G.ne_of_adj ha (congrArg f h')
      · exact fun h' => H.ne_of_adj hb (congrArg f h')
    · intro hab
      have hne : f a ≠ f b := fun h' => hab (hf h')
      have : (G ⊔ H).Adj (f a) (f b) := by rw [h.sup_eq_top]; exact hne
      exact this

/-- **Milner / Larson Theorem** in `universe 0`: `ω ^ ω → (ω ^ ω, m)²` for all `m : ℕ`. -/
theorem milner_larson_zero (m : ℕ) :
    OrdinalCardinalRamsey.{0} (ω ^ ω) (ω ^ ω) m := by
  -- Handle trivial cases `m = 0` and `m = 1`.
  by_cases hm0 : m = 0
  · subst hm0
    intro _ _ _
    right
    refine ⟨∅, by simp, by simp⟩
  by_cases hm1 : m = 1
  · subst hm1
    intro _ _ _
    right
    have hne : Nonempty ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})).ToType :=
      Ordinal.nonempty_toType_iff.mpr (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)
    refine ⟨{Classical.arbitrary _}, SimpleGraph.isClique_singleton (a := Classical.arbitrary _), by simp⟩
  have hm2 : 2 ≤ m := by omega
  intro red blue hcompl
  -- Transport `(red, blue)` from `(ω ^ ω).ToType` to `WW` via `typeLT WW = ω ^ ω`.
  have hiso_ne : Nonempty (((· < ·) : ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})).ToType → _ → Prop) ≃r
      ((· < ·) : WW → WW → Prop)) :=
    Ordinal.type_eq.mp (by rw [Ordinal.type_toType, typeLT_WW])
  obtain ⟨eWW⟩ := hiso_ne
  let redW : SimpleGraph WW := red.comap eWW.symm
  let blueW : SimpleGraph WW := blue.comap eWW.symm
  have hcomplW : IsCompl redW blueW := isCompl_comap hcompl eWW.symm.injective
  -- Helper: push a red clique of `WW` back to `(ω ^ ω).ToType`.
  have push_red : ∀ S : Set WW, redW.IsClique S → typeLT S = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) →
      ∃ s : Set ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})).ToType,
        red.IsClique s ∧ typeLT s = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
    intro S hcl hty
    refine ⟨eWW.symm '' S, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hcl ha hb (fun h => hab (congrArg eWW.symm h))
    · let iso : ((· < ·) : ↑(eWW.symm '' S) → _ → Prop) ≃r ((· < ·) : ↑S → _ → Prop) :=
        { toFun := fun x => ⟨eWW x.1, by rcases x.2 with ⟨a, ha, hax⟩; rw [← hax]; simpa using ha⟩
          invFun := fun y => ⟨eWW.symm y.1, ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun y => Subtype.ext (by simp)
          map_rel_iff' := fun {a b} => eWW.map_rel_iff }
      exact (Ordinal.type_eq.mpr ⟨iso⟩).trans hty
  -- Helper: push a blue clique of `WW` back to `(ω ^ ω).ToType`.
  have push_blue : ∀ S : Set WW, blueW.IsClique S → #S = (m : Cardinal.{0}) →
      ∃ s : Set ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})).ToType,
        blue.IsClique s ∧ #s = (m : Cardinal.{0}) := by
    intro S hcl hcard
    refine ⟨eWW.symm '' S, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hcl ha hb (fun h => hab (congrArg eWW.symm h))
    · rw [Cardinal.mk_image_eq eWW.symm.injective, hcard]
  -- Define the 2-coloring `col : List ℕ → List ℕ → Bool` on `List ℕ` from `redW`.
  let col : List ℕ → List ℕ → Bool := fun xs ys =>
    if h : xs.Pairwise (· < ·) ∧ ys.Pairwise (· < ·) then
      @decide (redW.Adj ⟨xs, h.1⟩ ⟨ys, h.2⟩) (Classical.propDecidable _)
    else false
  -- Step 1: Apply Larson's Lemma 3.6 to `col`.
  obtain ⟨N, j_col, hN, hhom⟩ := larson_lemma_3_6 col
  -- Case 1: Some `l ≥ 1` has `j_col l = false` (blue).
  by_cases hblue_l : ∃ l : ℕ, 1 ≤ l ∧ j_col l = false
  · obtain ⟨l, hl, hjl⟩ := hblue_l
    right
    -- Apply Larson's Lemma 3.7 to `N' = N ∩ {z | Nat.nth (· ∈ N) l < z}`.
    let N' : Set ℕ := N ∩ {z | Nat.nth (· ∈ N) l + 1 ≤ z}
    have hN' : N'.Infinite := infinite_tail hN (Nat.nth (· ∈ N) l + 1)
    obtain ⟨x, hpw_x, hpair_x⟩ := larson_lemma_3_7 hN' hl m
    let f : Fin m → WW := fun i => ⟨x i, hpw_x i⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlen := (hpair_x i j hlt).1.2.choose_spec.1
        have heq := congrArg (fun w : WW => w.val.length) hij
        dsimp only [f] at heq
        omega
      · have hlen := (hpair_x j i hgt).1.2.choose_spec.1
        have heq := congrArg (fun w : WW => w.val.length) hij
        dsimp only [f] at heq
        omega
    apply push_blue (Set.range f)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      have hne_ij : i ≠ j := fun h => hij (congrArg f h)
      have hpair_blue : ∀ {a b : Fin m}, a < b → blueW.Adj (f a) (f b) := by
        intro a b hab
        obtain ⟨hfp, hmem⟩ := hpair_x a b hab
        have hcol_eq : col (x a) (x b) = false := by
          rw [← hjl]
          exact hhom l (x a) (x b) hfp fun z hz => by
            have hz' := hmem z hz
            exact ⟨by have : Nat.nth (· ∈ N) l + 1 ≤ z := hz'.2; omega, hz'.1⟩
        have hnot_red : ¬ redW.Adj (f a) (f b) := by
          intro hred
          have hcol_def : col (x a) (x b) =
              @decide (redW.Adj (f a) (f b)) (Classical.propDecidable _) :=
            dite_eq_left ⟨hpw_x a, hpw_x b⟩
          rw [hcol_def, @decide_eq_true _ (Classical.propDecidable _) hred] at hcol_eq
          exact Bool.noConfusion hcol_eq
        have hne_f : f a ≠ f b := fun h => (ne_of_lt hab) (hf_inj h)
        have hsup : (redW ⊔ blueW).Adj (f a) (f b) := by rw [hcomplW.sup_eq_top]; exact hne_f
        exact hsup.resolve_left hnot_red
      rcases lt_or_gt_of_ne hne_ij with hlt | hgt
      · exact hpair_blue hlt
      · exact (blueW.adj_comm _ _).mp (hpair_blue hgt)
    · rw [Cardinal.mk_range_eq f hf_inj, Cardinal.mk_fin]
  · -- Case 2: Every `l ≥ 1` has `j_col l = true` (red).
    push Not at hblue_l
    have hj_red : ∀ l, 1 ≤ l → j_col l = true := fun l hl =>
      Bool.eq_true_of_not_eq_false (hblue_l l hl)
    -- For each `n : ℕ`, set `r n = 1 + n * (m - 1)` (strictly increasing in `n` since `m ≥ 2`).
    let r : ℕ → ℕ := fun n => 1 + n * (m - 1)
    have hr_pos : ∀ n, 1 ≤ r n := fun n => by dsimp only [r]; omega
    have hr_strict : StrictMono r := fun a b hab => by
      dsimp only [r]
      have : a * (m - 1) < b * (m - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
      omega
    -- Embed `WWn (r n)` into `WW` via `larsonElem N (r n)` on shifted tuples.
    let emb (n : ℕ) (u : WWn (r n)) : WW :=
      ⟨larsonElem N (r n) (u.1.val.map (· + (r n + 1))),
        larsonElem_pairwise hN (hr_pos n) (by simp [u.2])
          (by rw [List.pairwise_map]; exact List.Pairwise.imp (fun {a b} hab => by omega) u.1.pw)
          (fun k hk => by simp only [List.mem_map] at hk; obtain ⟨z, _, rfl⟩ := hk; omega)⟩
    have hemb_strict : ∀ n, StrictMono (emb n) := by
      intro n u v huv
      have hlex_uv : List.Lex (· < ·) u.1.val v.1.val := by
        rcases huv with hlt | ⟨_, hlex⟩
        · rw [u.2, v.2] at hlt; exact absurd hlt (lt_irrefl _)
        · exact hlex
      have hlex_map : List.Lex (· < ·) (u.1.val.map (· + (r n + 1))) (v.1.val.map (· + (r n + 1))) := by
        have aux : ∀ {l₁ l₂ : List ℕ}, List.Lex (· < ·) l₁ l₂ →
            List.Lex (· < ·) (l₁.map (· + (r n + 1))) (l₂.map (· + (r n + 1))) := by
          intro l₁ l₂ h
          induction h with
          | nil => exact List.Lex.nil
          | rel hab => exact List.Lex.rel (by dsimp only; omega)
          | cons _ ih => exact List.Lex.cons ih
        exact aux hlex_uv
      refine Or.inr ⟨?_, ?_⟩
      · dsimp only [emb]
        rw [larsonElem_length hN (by simp [u.2]), larsonElem_length hN (by simp [v.2])]
      · exact larsonElem_strictMono_lex hN (hr_pos n) (by simp [u.2]) (by simp [v.2])
          (fun k hk => by simp only [List.mem_map] at hk; obtain ⟨z, _, rfl⟩ := hk; omega)
          hlex_map
    -- For each `n`, apply `finite_erdos_milner (n + 1) m` to the slice `emb n '' WWn (r n)`.
    have hslice : ∀ n : ℕ,
        (∃ S : Set (WWn (r n)), (redW.comap (emb n)).IsClique S ∧
          typeLT S = (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0})) ∨
        (∃ S : Set (WWn (r n)), (blueW.comap (emb n)).IsClique S ∧ #S = (m : Cardinal.{0})) := by
      intro n
      have heq_ord : typeLT (WWn (r n)) =
          typeLT ((ω : Ordinal.{0}) ^ ((1 + ((n + 1) - 1) * (m - 1) : ℕ) : Ordinal.{0})).ToType := by
        rw [Ordinal.type_toType, typeLT_wwn (r n)]
        rfl
      obtain ⟨eSlice⟩ := Ordinal.type_eq.mp heq_ord
      let redS := (redW.comap (emb n)).comap eSlice.symm
      let blueS := (blueW.comap (emb n)).comap eSlice.symm
      have hcomplS : IsCompl redS blueS :=
        isCompl_comap (isCompl_comap hcomplW (hemb_strict n).injective) eSlice.symm.injective
      rcases finite_erdos_milner (n + 1) (by omega) m (by omega) redS blueS hcomplS with
        ⟨s, hcl, hty⟩ | ⟨g, hg_inj, hg_adj⟩
      · left
        refine ⟨eSlice.symm '' s, ?_, ?_⟩
        · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact hcl ha hb (fun h => hab (congrArg eSlice.symm h))
        · let iso : ((· < ·) : ↑(eSlice.symm '' s) → _ → Prop) ≃r ((· < ·) : ↑s → _ → Prop) :=
            { toFun := fun x => ⟨eSlice x.1, by rcases x.2 with ⟨a, ha, hax⟩; rw [← hax]; simpa using ha⟩
              invFun := fun y => ⟨eSlice.symm y.1, ⟨y.1, y.2, rfl⟩⟩
              left_inv := fun x => Subtype.ext (by simp)
              right_inv := fun y => Subtype.ext (by simp)
              map_rel_iff' := fun {a b} => eSlice.map_rel_iff }
          exact (Ordinal.type_eq.mpr ⟨iso⟩).trans hty
      · right
        refine ⟨Set.range (eSlice.symm ∘ g), ?_, ?_⟩
        · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
          have hne_ij : i ≠ j := fun h => hij (congrArg (eSlice.symm ∘ g) h)
          exact hg_adj i j hne_ij
        · rw [Cardinal.mk_range_eq _ (eSlice.symm.injective.comp hg_inj), Cardinal.mk_fin]
    -- If ANY slice has a blue `m`-clique, we win immediately!
    by_cases hblue_slice : ∃ n : ℕ, ∃ S : Set (WWn (r n)),
        (blueW.comap (emb n)).IsClique S ∧ #S = (m : Cardinal.{0})
    · obtain ⟨n, S, hcl, hcard⟩ := hblue_slice
      right
      apply push_blue (emb n '' S)
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hcl ha hb (fun h => hab (congrArg (emb n) h))
      · rw [Cardinal.mk_image_eq (hemb_strict n).injective, hcard]
    · -- Otherwise EVERY slice `n` has a red clique `S n` of order type `ω ^ (n + 1)`!
      push Not at hblue_slice
      have hex_red : ∀ n : ℕ, ∃ S : Set (WWn (r n)),
          (redW.comap (emb n)).IsClique S ∧
          typeLT S = (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0}) := fun n =>
        (hslice n).resolve_right (fun ⟨S, hcl, hcard⟩ => hblue_slice n S hcl hcard)
      choose S hS_cl hS_ty using hex_red
      left
      let Y : Set WW := ⋃ n : ℕ, emb n '' S n
      apply push_red Y
      · -- Every pair of distinct elements of `Y` is red!
        intro a ha b hb hab
        rw [Set.mem_iUnion] at ha hb
        obtain ⟨n₁, u₁, hu₁, rfl⟩ := ha
        obtain ⟨n₂, u₂, hu₂, rfl⟩ := hb
        rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · -- Cross-level pair `n₁ < n₂`: use Larson's Lemma 3.8 + Lemma 3.6 + `hj_red`!
          obtain ⟨l, hl1, _, hfp, hall⟩ := larson_lemma_3_8 hN (hr_pos n₁) (hr_strict hlt)
            (ks := u₁.1.val.map (· + (r n₁ + 1))) (ps := u₂.1.val.map (· + (r n₂ + 1)))
            (by simp [u₁.2])
            (by rw [List.pairwise_map]; exact List.Pairwise.imp (fun {x y} hxy => by omega) u₁.1.pw)
            (fun k hk => by simp only [List.mem_map] at hk; obtain ⟨z, _, rfl⟩ := hk; omega)
            (by simp [u₂.2])
            (by rw [List.pairwise_map]; exact List.Pairwise.imp (fun {x y} hxy => by omega) u₂.1.pw)
            (fun k hk => by simp only [List.mem_map] at hk; obtain ⟨z, _, rfl⟩ := hk; omega)
          have hcol_true : col (emb n₁ u₁).val (emb n₂ u₂).val = true := by
            rw [hhom l _ _ hfp hall, hj_red l hl1]
          have hcol_def : col (emb n₁ u₁).val (emb n₂ u₂).val =
              @decide (redW.Adj (emb n₁ u₁) (emb n₂ u₂)) (Classical.propDecidable _) :=
            dite_eq_left ⟨(emb n₁ u₁).pw, (emb n₂ u₂).pw⟩
          rw [hcol_def] at hcol_true
          exact @of_decide_eq_true _ (Classical.propDecidable _) hcol_true
        · -- Same-level pair `n₁ = n₂`: red by `hS_cl n₁`!
          exact hS_cl n₁ hu₁ hu₂ (fun h => hab (congrArg (emb n₁) h))
        · -- Cross-level pair `n₂ < n₁`: symmetric!
          obtain ⟨l, hl1, _, hfp, hall⟩ := larson_lemma_3_8 hN (hr_pos n₂) (hr_strict hgt)
            (ks := u₂.1.val.map (· + (r n₂ + 1))) (ps := u₁.1.val.map (· + (r n₁ + 1)))
            (by simp [u₂.2])
            (by rw [List.pairwise_map]; exact List.Pairwise.imp (fun {x y} hxy => by omega) u₂.1.pw)
            (fun k hk => by simp only [List.mem_map] at hk; obtain ⟨z, _, rfl⟩ := hk; omega)
            (by simp [u₁.2])
            (by rw [List.pairwise_map]; exact List.Pairwise.imp (fun {x y} hxy => by omega) u₁.1.pw)
            (fun k hk => by simp only [List.mem_map] at hk; obtain ⟨z, _, rfl⟩ := hk; omega)
          have hcol_true : col (emb n₂ u₂).val (emb n₁ u₁).val = true := by
            rw [hhom l _ _ hfp hall, hj_red l hl1]
          have hcol_def : col (emb n₂ u₂).val (emb n₁ u₁).val =
              @decide (redW.Adj (emb n₂ u₂) (emb n₁ u₁)) (Classical.propDecidable _) :=
            dite_eq_left ⟨(emb n₂ u₂).pw, (emb n₁ u₁).pw⟩
          rw [hcol_def] at hcol_true
          exact (redW.adj_comm _ _).mp (@of_decide_eq_true _ (Classical.propDecidable _) hcol_true)
      · -- `typeLT Y = ω ^ ω` by `le_antisymm`!
        apply le_antisymm
        · rw [← typeLT_WW, Ordinal.type_le_iff']
          exact ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩
        · rw [Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero Ordinal.isSuccLimit_omega0]
          intro a ha
          obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
          have hle1 : (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) ≤
              (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0}) :=
            Ordinal.opow_le_opow_right Ordinal.omega0_pos (by exact_mod_cast Nat.le_succ n)
          refine hle1.trans ?_
          rw [← hS_ty n, Ordinal.type_le_iff']
          refine ⟨⟨⟨fun x => ⟨emb n x.1, Set.mem_iUnion.mpr ⟨n, x.1, x.2, rfl⟩⟩,
            fun x y h => Subtype.ext ((hemb_strict n).injective (congrArg Subtype.val h))⟩,
            fun {a b} => (hemb_strict n).lt_iff_lt⟩⟩

/-! ### Universe Lift from `Ordinal.{0}` to `Ordinal.{u}` -/

private lemma lift_omega0_opow_nat (n : ℕ) :
    Ordinal.lift.{u, 0} ((ω : Ordinal.{0}) ^ (n : Ordinal.{0})) =
      (ω : Ordinal.{u}) ^ (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, Ordinal.opow_add_one, Ordinal.opow_add_one,
      Ordinal.lift_mul, ih, Ordinal.lift_omega0]

private lemma lift_omega0_opow_omega0 :
    Ordinal.lift.{u, 0} ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) =
      (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) := by
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    -- `ω^ω` is `< lift (ω^ω)`, so `ω^ω = lift b` for some `b < ω^ω`!
    obtain ⟨b, hb⟩ := Ordinal.mem_range_lift_of_le (le_of_lt hlt)
    have hb_lt : b < (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) :=
      Ordinal.lift_lt.mp (hb.symm ▸ hlt)
    obtain ⟨c, hc, k, hk⟩ := (Ordinal.lt_omega0_opow Ordinal.omega0_ne_zero).mp hb_lt
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hc
    have hb_le : b < (ω : Ordinal.{0}) ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
      refine hk.trans ?_
      rw [Nat.cast_succ, Ordinal.opow_add_one]
      exact (Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono
        (Ordinal.natCast_lt_omega0 k)
    have h1 : (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) <
        (ω : Ordinal.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
      rw [← hb, ← lift_omega0_opow_nat (n + 1)]
      exact Ordinal.lift_lt.mpr hb_le
    have h2 : (ω : Ordinal.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u}) <
        (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Ordinal.natCast_lt_omega0 _)
    exact lt_irrefl _ (h1.trans h2)
  · rw [Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero Ordinal.isSuccLimit_omega0]
    intro a ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    rw [← lift_omega0_opow_nat n]
    exact Ordinal.lift_le.mpr (Ordinal.opow_le_opow_right Ordinal.omega0_pos
      (le_of_lt (Ordinal.natCast_lt_omega0 n)))

end Erdos590Larson

namespace Erdos590

/--
Let `m` be a finite cardinal `< ω`. Let `α` be the infinite ordinal `ω ^ ω`.
Milner proved that for any red/blue coloring of the edges of `K_α`, there is either a
red `K_α` or a blue `K_m`. A shorter proof was found by Larson (1973).
-/
private lemma finite_cardinal_aux (m : ℕ) :
    OrdinalCardinalRamsey.{u} (ω ^ ω) (ω ^ ω) m := by
  intro red blue hcompl
  have heq : Ordinal.lift.{u, 0} (typeLT ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})).ToType) =
      Ordinal.lift.{u, u} (typeLT ((ω : Ordinal.{u}) ^ (ω : Ordinal.{u})).ToType) := by
    rw [Ordinal.type_toType, Ordinal.type_toType, Ordinal.lift_id',
      Erdos590Larson.lift_omega0_opow_omega0.{u}]
  obtain ⟨eLift⟩ := Ordinal.lift_type_eq.{0, u, u}.mp heq
  let red0 : SimpleGraph ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})).ToType := red.comap eLift
  let blue0 : SimpleGraph ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})).ToType := blue.comap eLift
  have hcompl0 : IsCompl red0 blue0 := Erdos590Larson.isCompl_comap hcompl eLift.injective
  rcases Erdos590Larson.milner_larson_zero m red0 blue0 hcompl0 with
    ⟨s, hcl, hty⟩ | ⟨s, hcl, hcard⟩
  · left
    refine ⟨eLift '' s, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hcl ha hb (fun h => hab (congrArg eLift h))
    · have hiso : ((· < ·) : s → s → Prop) ≃r ((· < ·) : (eLift '' s : Set _) → _ → Prop) :=
        { toFun := fun x => ⟨eLift x.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨eLift.symm y.1, by rcases y.2 with ⟨a, ha, hay⟩; rw [← hay]; simpa using ha⟩
          left_inv := fun x => Subtype.ext (by simp)
          right_inv := fun y => Subtype.ext (by simp)
          map_rel_iff' := fun {a b} => eLift.map_rel_iff }
      have hlift := Ordinal.lift_type_eq.{0, u, u}.mpr ⟨hiso⟩
      rw [Ordinal.lift_id', hty, Erdos590Larson.lift_omega0_opow_omega0.{u}] at hlift
      exact hlift.symm
  · right
    refine ⟨eLift '' s, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hcl ha hb (fun h => hab (congrArg eLift h))
    · have hmk := Cardinal.mk_image_eq_lift eLift s eLift.injective
      rw [Cardinal.lift_id'.{0, u}] at hmk
      rw [hmk, hcard, Cardinal.lift_natCast]

theorem erdos_590.variants.finite_cardinal (m : ℕ) :
    OrdinalCardinalRamsey (ω ^ ω) (ω ^ ω) m :=
  finite_cardinal_aux m

end Erdos590
