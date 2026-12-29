module

public import Erdos590Larson.NashWilliams

@[expose] public section

/-!
# Larson's Interaction Schemes

We formalize Jean Larson's interaction schemes (1973, Definition 3.5) following
Džamonja–Koutsoukou-Argyraki–Paulson (2021):
- `accLengths`: cumulative lengths of nonempty blocks
- `interact`: alternating concatenation of two lists of blocks
- `FormBody ka kb xs ys zs`: interaction scheme predicate for `(xs, ys)` with `|xs| < |ys|`
- `FormBody_unique`: `xs, ys` uniquely determine `zs`
- `FormBody_injective`: `zs` uniquely determines `xs, ys`
- `FormBody_thin`: for fixed `(ka, kb)` with `1 ≤ kb ≤ ka ≤ kb + 1`, the set of
  interaction schemes `{zs.toFinset | FormBody ka kb xs ys zs}` is a `Thin` family
  (Larson's Lemma 3.11), ready for `nash_williams_two`.
-/

namespace Erdos590Larson

open scoped Classical

/-! ### Basic List Utilities -/

/-- Every element of `s` is strictly less than every element of `t`. -/
def ListLT (s t : List ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, x < y

lemma listLT_nil_left (t : List ℕ) : ListLT [] t := fun _ hx => by simp at hx

lemma listLT_nil_right (s : List ℕ) : ListLT s [] := fun _ _ _ hy => by simp at hy

lemma listLT_append_left {s₁ s₂ t : List ℕ} :
    ListLT (s₁ ++ s₂) t ↔ ListLT s₁ t ∧ ListLT s₂ t := by
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x (List.mem_append_left _ hx) y hy,
      fun x hx y hy => h x (List.mem_append_right _ hx) y hy⟩
  · rintro ⟨h₁, h₂⟩ x hx y hy
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · exact h₁ x hx₁ y hy
    · exact h₂ x hx₂ y hy

lemma listLT_append_right {s t₁ t₂ : List ℕ} :
    ListLT s (t₁ ++ t₂) ↔ ListLT s t₁ ∧ ListLT s t₂ := by
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x hx y (List.mem_append_left _ hy),
      fun x hx y hy => h x hx y (List.mem_append_right _ hy)⟩
  · rintro ⟨h₁, h₂⟩ x hx y hy
    rcases List.mem_append.mp hy with hy₁ | hy₂
    · exact h₁ x hx y hy₁
    · exact h₂ x hx y hy₂

lemma listLT_trans {s t u : List ℕ} (ht : t ≠ []) (hst : ListLT s t) (htu : ListLT t u) :
    ListLT s u := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil t ht
  exact fun x hx y hy => lt_trans (hst x hx m hm) (htu m hm y hy)

/-- `Pairwise (· < ·)` for `s ++ t` decomposes into `Pairwise` on each half plus `ListLT s t`. -/
lemma pairwise_lt_append {s t : List ℕ} :
    (s ++ t).Pairwise (· < ·) ↔ s.Pairwise (· < ·) ∧ t.Pairwise (· < ·) ∧ ListLT s t := by
  rw [List.pairwise_append]
  rfl

/-- For strictly sorted lists `s` and `t`, `s.toFinset = t.toFinset` implies `s = t`. -/
lemma eq_of_pairwise_lt_toFinset_eq {s t : List ℕ}
    (hs : s.Pairwise (· < ·)) (ht : t.Pairwise (· < ·))
    (heq : s.toFinset = t.toFinset) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b tb =>
      have hb : b ∈ ([] : List ℕ).toFinset := heq ▸ List.mem_toFinset.mpr List.mem_cons_self
      simp at hb
  | cons a sa ih =>
    cases t with
    | nil =>
      have ha : a ∈ ([] : List ℕ).toFinset := heq.symm ▸ List.mem_toFinset.mpr List.mem_cons_self
      simp at ha
    | cons b tb =>
      rw [List.pairwise_cons] at hs ht
      have hab : a = b := by
        have ha_in : a ∈ b :: tb := List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr List.mem_cons_self)
        have hb_in : b ∈ a :: sa := List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
        rcases List.mem_cons.mp ha_in with rfl | hatb
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hbsa
          · rfl
          · have h1 : b < a := ht.1 a hatb
            have h2 : a < b := hs.1 b hbsa
            omega
      subst hab
      congr 1
      apply ih hs.2 ht.2
      ext x
      simp only [List.mem_toFinset]
      have hiff : x ∈ a :: sa ↔ x ∈ a :: tb := by
        simpa [List.mem_toFinset] using congrArg (x ∈ ·) heq
      constructor
      · intro hx
        have hxa : x ≠ a := ne_of_gt (hs.1 x hx)
        exact (List.mem_cons.mp (hiff.mp (List.mem_cons_of_mem a hx))).resolve_left hxa
      · intro hx
        have hxa : x ≠ a := ne_of_gt (ht.1 x hx)
        exact (List.mem_cons.mp (hiff.mpr (List.mem_cons_of_mem a hx))).resolve_left hxa

/-- For strictly sorted lists `s` and `t`, `InitSeg s.toFinset t.toFinset` implies `s <+: t`. -/
lemma prefix_of_pairwise_lt_initSeg {s t : List ℕ}
    (hs : s.Pairwise (· < ·)) (ht : t.Pairwise (· < ·))
    (hseg : InitSeg s.toFinset t.toFinset) : s <+: t := by
  induction s generalizing t with
  | nil => exact List.nil_prefix
  | cons a sa ih =>
    cases t with
    | nil =>
      have ha : a ∈ ([] : List ℕ).toFinset := hseg.1 (List.mem_toFinset.mpr List.mem_cons_self)
      simp at ha
    | cons b tb =>
      rw [List.pairwise_cons] at hs ht
      have ha_in : a ∈ b :: tb := List.mem_toFinset.mp (hseg.1 (List.mem_toFinset.mpr List.mem_cons_self))
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | hatb
        · rfl
        · exfalso
          have hba : b < a := ht.1 a hatb
          by_cases hbin : b ∈ (a :: sa).toFinset
          · rcases List.mem_cons.mp (List.mem_toFinset.mp hbin) with rfl | hbsa
            · exact lt_irrefl _ hba
            · exact lt_asymm hba (hs.1 b hbsa)
          · have hab' : a < b := hseg.2 a (List.mem_toFinset.mpr List.mem_cons_self)
              b (List.mem_toFinset.mpr List.mem_cons_self) hbin
            exact lt_asymm hba hab'
      subst hab
      refine List.cons_prefix_cons.mpr ⟨rfl, ih hs.2 ht.2 ?_⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        have hxsa : x ∈ sa := List.mem_toFinset.mp hx
        have hxa : x ≠ a := ne_of_gt (hs.1 x hxsa)
        have hxt : x ∈ a :: tb :=
          List.mem_toFinset.mp (hseg.1 (List.mem_toFinset.mpr (List.mem_cons_of_mem a hxsa)))
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hxt).resolve_left hxa)
      · intro x hx y hy hysa
        have hxsa : x ∈ sa := List.mem_toFinset.mp hx
        have hytb : y ∈ tb := List.mem_toFinset.mp hy
        have hya : y ≠ a := ne_of_gt (ht.1 y hytb)
        have hynot : y ∉ (a :: sa).toFinset := by
          intro hmem
          rcases List.mem_cons.mp (List.mem_toFinset.mp hmem) with rfl | h
          · exact hya rfl
          · exact hysa (List.mem_toFinset.mpr h)
        exact hseg.2 x (List.mem_toFinset.mpr (List.mem_cons_of_mem a hxsa))
          y (List.mem_toFinset.mpr (List.mem_cons_of_mem a hytb)) hynot

/-! ### `accLengths` and `interact` -/

/-- Accumulated lengths of a list of lists, starting from accumulator `acc`. -/
def accLengths {α : Type*} : ℕ → List (List α) → List ℕ
  | _, [] => []
  | acc, l :: ls => (acc + l.length) :: accLengths (acc + l.length) ls

lemma accLengths_length {α : Type*} (acc : ℕ) (ls : List (List α)) :
    (accLengths acc ls).length = ls.length := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih => simp [accLengths, ih]

lemma accLengths_gt_acc {α : Type*} (acc : ℕ) (ls : List (List α))
    (hne : ∀ l ∈ ls, l ≠ []) :
    ∀ x ∈ accLengths acc ls, acc < x := by
  induction ls generalizing acc with
  | nil => simp [accLengths]
  | cons l ls ih =>
    intro x hx
    simp only [accLengths, List.mem_cons] at hx
    have hl : 0 < l.length := List.length_pos_of_ne_nil (hne l List.mem_cons_self)
    rcases hx with rfl | hx'
    · omega
    · have hgt := ih (acc + l.length) (fun l' hl' => hne l' (List.mem_cons_of_mem _ hl')) x hx'
      omega

lemma accLengths_pairwise {α : Type*} (acc : ℕ) (ls : List (List α))
    (hne : ∀ l ∈ ls, l ≠ []) :
    (accLengths acc ls).Pairwise (· < ·) := by
  induction ls generalizing acc with
  | nil => simp [accLengths]
  | cons l ls ih =>
    simp only [accLengths, List.pairwise_cons]
    refine ⟨?_, ih (acc + l.length) (fun l' hl' => hne l' (List.mem_cons_of_mem _ hl'))⟩
    exact accLengths_gt_acc (acc + l.length) ls (fun l' hl' => hne l' (List.mem_cons_of_mem _ hl'))

lemma accLengths_eq_imp_lengths_eq {α : Type*} (acc : ℕ) (ls₁ ls₂ : List (List α))
    (heq : accLengths acc ls₁ = accLengths acc ls₂) :
    ls₁.map List.length = ls₂.map List.length := by
  induction ls₁ generalizing acc ls₂ with
  | nil =>
    cases ls₂ with
    | nil => rfl
    | cons _ _ => simp [accLengths] at heq
  | cons l₁ ls₁ ih =>
    cases ls₂ with
    | nil => simp [accLengths] at heq
    | cons l₂ ls₂ =>
      simp only [accLengths, List.cons.injEq] at heq
      have hlen : l₁.length = l₂.length := by omega
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨hlen, ?_⟩
      rw [hlen] at heq
      exact ih (acc + l₂.length) ls₂ heq.2

lemma accLengths_getLast {α : Type*} (acc : ℕ) (l : List α) (ls : List (List α)) :
    (accLengths acc (l :: ls)).getLast (by simp [accLengths]) =
      acc + (l :: ls).flatten.length := by
  induction ls generalizing acc l with
  | nil => simp [accLengths]
  | cons l₂ ls ih =>
    have hne : accLengths (acc + l.length) (l₂ :: ls) ≠ [] := by simp [accLengths]
    change ((acc + l.length) :: accLengths (acc + l.length) (l₂ :: ls)).getLast _ = _
    rw [List.getLast_cons hne, ih]
    simp [Nat.add_assoc]

/-- Alternating concatenation of two lists of lists. -/
def interact {α : Type*} : List (List α) → List (List α) → List α
  | [], ys => ys.flatten
  | xs, [] => xs.flatten
  | x :: xs, y :: ys => x ++ y ++ interact xs ys

lemma interact_nil_left {α : Type*} (ys : List (List α)) : interact [] ys = ys.flatten := rfl

lemma interact_nil_right {α : Type*} (xs : List (List α)) : interact xs [] = xs.flatten := by
  cases xs <;> rfl

lemma interact_cons_cons {α : Type*} (x : List α) (xs : List (List α))
    (y : List α) (ys : List (List α)) :
    interact (x :: xs) (y :: ys) = x ++ y ++ interact xs ys := rfl

lemma interact_length {α : Type*} (xs ys : List (List α)) :
    (interact xs ys).length = xs.flatten.length + ys.flatten.length := by
  induction xs generalizing ys with
  | nil => simp [interact]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interact]
    | cons y ys =>
      simp only [interact, List.length_append, ih, List.flatten_cons]
      omega

lemma mem_interact_iff {α : Type*} (xs ys : List (List α)) (z : α) :
    z ∈ interact xs ys ↔ z ∈ xs.flatten ∨ z ∈ ys.flatten := by
  induction xs generalizing ys with
  | nil => simp [interact]
  | cons x xs ih =>
    cases ys with
    | nil => simp [interact]
    | cons y ys =>
      simp only [interact, List.mem_append, ih, List.flatten_cons]
      tauto

/-- If `interact xs ys = interact xs' ys'` and the block lengths match, then
`xs = xs'` and `ys = ys'`. -/
lemma interact_eq_imp_eq_of_lengths_eq {α : Type*}
    {xs xs' ys ys' : List (List α)}
    (hlenx : xs.map List.length = xs'.map List.length)
    (hleny : ys.map List.length = ys'.map List.length)
    (heq : interact xs ys = interact xs' ys') :
    xs = xs' ∧ ys = ys' := by
  induction xs generalizing xs' ys ys' with
  | nil =>
    cases xs' with
    | nil =>
      refine ⟨rfl, ?_⟩
      simp only [interact] at heq
      clear hlenx
      induction ys generalizing ys' with
      | nil => cases ys' <;> simp_all
      | cons y ys ihy =>
        cases ys' with
        | nil => simp at hleny
        | cons y' ys' =>
          simp only [List.map_cons, List.cons.injEq] at hleny
          simp only [List.flatten_cons] at heq
          have ⟨hy, hrest⟩ := List.append_inj heq hleny.1
          exact congrArg₂ List.cons hy (ihy hleny.2 hrest)
    | cons _ _ => simp at hlenx
  | cons x xs ih =>
    cases xs' with
    | nil => simp at hlenx
    | cons x' xs' =>
      simp only [List.map_cons, List.cons.injEq] at hlenx
      cases ys with
      | nil =>
        cases ys' with
        | nil =>
          refine ⟨?_, rfl⟩
          simp only [interact, List.flatten_cons] at heq
          have ⟨hx, hrest⟩ := List.append_inj heq hlenx.1
          have hsub := ih hlenx.2 (ys := []) (ys' := []) rfl
            (by simpa [interact_nil_right] using hrest)
          exact congrArg₂ List.cons hx hsub.1
        | cons _ _ => simp at hleny
      | cons y ys =>
        cases ys' with
        | nil => simp at hleny
        | cons y' ys' =>
          simp only [List.map_cons, List.cons.injEq] at hleny
          simp only [interact, List.append_assoc] at heq
          have ⟨hx, hrest1⟩ := List.append_inj heq hlenx.1
          have ⟨hy, hrest2⟩ := List.append_inj hrest1 hleny.1
          have ⟨hxs, hys⟩ := ih hlenx.2 hleny.2 hrest2
          exact ⟨congrArg₂ List.cons hx hxs, congrArg₂ List.cons hy hys⟩

/-- `Pairwise (· < ·)` criterion for `interact xs ys`. -/
lemma pairwise_lt_interact {xs ys : List (List ℕ)}
    (hxy : ys.length ≤ xs.length) (hyx : xs.length ≤ ys.length + 1)
    (hxs : ∀ x ∈ xs, x.Pairwise (· < ·))
    (hys : ∀ y ∈ ys, y.Pairwise (· < ·))
    (hne_x : ∀ x ∈ xs, x ≠ [])
    (hne_y : ∀ y ∈ ys, y ≠ [])
    (h_lt_xy : ∀ n (hx : n < xs.length) (hy : n < ys.length), ListLT xs[n] ys[n])
    (h_lt_yx : ∀ n (hy : n < ys.length) (hx : n + 1 < xs.length), ListLT ys[n] xs[n + 1]) :
    (interact xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [interact]
    | cons _ _ => simp at hxy
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        simpa [interact] using hxs x List.mem_cons_self
      | cons _ _ =>
        simp at hyx
    | cons y ys =>
      simp only [interact, List.append_assoc, pairwise_lt_append]
      have hpw_x : x.Pairwise (· < ·) := hxs x List.mem_cons_self
      have hpw_y : y.Pairwise (· < ·) := hys y List.mem_cons_self
      have hlt_x_y : ListLT x y := h_lt_xy 0 (by simp) (by simp)
      have hpw_rest : (interact xs ys).Pairwise (· < ·) := by
        apply ih (by simpa using hxy) (by simpa using hyx)
        · exact fun u hu => hxs u (List.mem_cons_of_mem _ hu)
        · exact fun v hv => hys v (List.mem_cons_of_mem _ hv)
        · exact fun u hu => hne_x u (List.mem_cons_of_mem _ hu)
        · exact fun v hv => hne_y v (List.mem_cons_of_mem _ hv)
        · intro n hx hy
          exact h_lt_xy (n + 1) (by simpa using hx) (by simpa using hy)
        · intro n hy hx
          exact h_lt_yx (n + 1) (by simpa using hy) (by simpa using hx)
      have hlt_y_rest : ListLT y (interact xs ys) := by
        intro a ha b hb
        rw [mem_interact_iff] at hb
        -- Every element of `xs` and `ys` is strictly above `y` by transitivity along the chain.
        have hchain : ∀ n (hx : n < xs.length), ListLT y xs[n] := by
          intro n
          induction n with
          | zero =>
            intro hx
            exact h_lt_yx 0 (by simp) (by simpa using hx)
          | succ n ihn =>
            intro hx
            have hn_xs : n < xs.length := by omega
            have hn_ys : n < ys.length := by simp at hyx; omega
            have h1 : ListLT y xs[n] := ihn hn_xs
            have h2 : ListLT xs[n] ys[n] :=
              h_lt_xy (n + 1) (by simpa using hn_xs) (by simpa using hn_ys)
            have h3 : ListLT ys[n] xs[n + 1] :=
              h_lt_yx (n + 1) (by simpa using hn_ys) (by simpa using hx)
            have hne1 : xs[n] ≠ [] := hne_x _ (List.mem_cons_of_mem _ (List.getElem_mem hn_xs))
            have hne2 : ys[n] ≠ [] := hne_y _ (List.mem_cons_of_mem _ (List.getElem_mem hn_ys))
            exact listLT_trans hne2 (listLT_trans hne1 h1 h2) h3
        rcases hb with hbx | hby
        · rw [List.mem_flatten] at hbx
          obtain ⟨u, hu, hbu⟩ := hbx
          obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hu
          exact hchain n hn a ha b hbu
        · rw [List.mem_flatten] at hby
          obtain ⟨v, hv, hbv⟩ := hby
          obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hv
          have hn_xs : n < xs.length := by simp at hxy; omega
          have h1 : ListLT y xs[n] := hchain n hn_xs
          have h2 : ListLT xs[n] ys[n] :=
            h_lt_xy (n + 1) (by simpa using hn_xs) (by simpa using hn)
          have hne1 : xs[n] ≠ [] := hne_x _ (List.mem_cons_of_mem _ (List.getElem_mem hn_xs))
          exact listLT_trans hne1 h1 h2 a ha b hbv
      have hlt_x_rest : ListLT x (interact xs ys) :=
        listLT_trans (hne_y y List.mem_cons_self) hlt_x_y hlt_y_rest
      exact ⟨hpw_x, ⟨hpw_y, hpw_rest, hlt_y_rest⟩, listLT_append_right.mpr ⟨hlt_x_y, hlt_x_rest⟩⟩

/-! ### `FormBody`, Uniqueness, Injectivity, and Thinness -/

/-- Number of `a`-blocks for form `l ≥ 1`: `k` for `l = 2k - 1`, `k + 1` for `l = 2k`. -/
def kaOfForm (l : ℕ) : ℕ := (l + 2) / 2

/-- Number of `b`-blocks for form `l ≥ 1`: `k` for both `l = 2k - 1` and `l = 2k`. -/
def kbOfForm (l : ℕ) : ℕ := (l + 1) / 2

lemma kbOfForm_pos {l : ℕ} (hl : 1 ≤ l) : 1 ≤ kbOfForm l := by
  unfold kbOfForm; omega

lemma kbOfForm_le_kaOfForm (l : ℕ) : kbOfForm l ≤ kaOfForm l := by
  unfold kaOfForm kbOfForm; omega

lemma kaOfForm_le_kbOfForm_succ (l : ℕ) : kaOfForm l ≤ kbOfForm l + 1 := by
  unfold kaOfForm kbOfForm; omega

lemma kaOfForm_add_kbOfForm {l : ℕ} (hl : 1 ≤ l) : kaOfForm l + kbOfForm l - 1 = l := by
  unfold kaOfForm kbOfForm; omega

/-- Larson's Definition 3.5 (`Form_Body` in Džamonja–Koutsoukou-Argyraki–Paulson 2021):
`zs` is the interaction scheme of `(xs, ys)` with `ka` blocks for `xs` and `kb` blocks for `ys`. -/
def FormBody (ka kb : ℕ) (xs ys zs : List ℕ) : Prop :=
  xs.length < ys.length ∧
  ∃ (a : List ℕ) (as : List (List ℕ)) (b : List ℕ) (bs : List (List ℕ)),
    xs = (a :: as).flatten ∧
    ys = (b :: bs).flatten ∧
    (∀ u ∈ a :: as, u ≠ []) ∧
    (∀ v ∈ b :: bs, v ≠ []) ∧
    (a :: as).length = ka ∧
    (b :: bs).length = kb ∧
    zs = accLengths 0 (a :: as) ++ a ++ accLengths 0 (b :: bs) ++ b ++ interact as bs ∧
    zs.Pairwise (· < ·)

/-- Helper: if `as, bs` and `as', bs'` have the same flattens, same lengths, nonempty blocks,
and strictly sorted `interact`, then `as = as'` and `bs = bs'`. -/
lemma interaction_scheme_unique_aux :
    ∀ n : ℕ, ∀ (as as' bs bs' : List (List ℕ)),
      as.length + bs.length = n →
      as.flatten = as'.flatten →
      bs.flatten = bs'.flatten →
      (∀ u ∈ as, u ≠ []) → (∀ v ∈ bs, v ≠ []) →
      (∀ u ∈ as', u ≠ []) → (∀ v ∈ bs', v ≠ []) →
      (interact as bs).Pairwise (· < ·) →
      (interact as' bs').Pairwise (· < ·) →
      bs.length ≤ as.length → as.length ≤ bs.length + 1 →
      as.length = as'.length → bs.length = bs'.length →
      as = as' ∧ bs = bs' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro as as' bs bs' hsum hfa hfb hnea hneb hnea' hneb' hpwa hpwb hba hab hlena hlenb
    cases bs with
    | nil =>
      cases bs' with
      | nil =>
        refine ⟨?_, rfl⟩
        cases as with
        | nil => cases as' <;> simp_all
        | cons u us =>
          cases us with
          | nil =>
            cases as' with
            | nil => simp at hlena
            | cons u' us' =>
              cases us' with
              | nil => simpa using hfa
              | cons _ _ => simp at hlena
          | cons _ _ => simp at hab
      | cons _ _ => simp at hlenb
    | cons v bs₁ =>
      cases bs' with
      | nil => simp at hlenb
      | cons v' bs₁' =>
        cases as with
        | nil => simp at hba
        | cons u as₁ =>
          cases as' with
          | nil => simp at hlena
          | cons u' as₁' =>
            have hne_u : u ≠ [] := hnea u List.mem_cons_self
            have hne_v : v ≠ [] := hneb v List.mem_cons_self
            have hne_u' : u' ≠ [] := hnea' u' List.mem_cons_self
            have hne_v' : v' ≠ [] := hneb' v' List.mem_cons_self
            simp only [interact, List.append_assoc, pairwise_lt_append] at hpwa hpwb
            -- Extract `v.head = v'.head` from `bs.flatten = bs'.flatten`.
            have hvb_eq : v.head hne_v = v'.head hne_v' := by
              have h1 : (v ++ bs₁.flatten).head (List.append_ne_nil_of_left_ne_nil hne_v _) =
                  v.head hne_v := List.head_append_of_ne_nil hne_v
              have h2 : (v' ++ bs₁'.flatten).head (List.append_ne_nil_of_left_ne_nil hne_v' _) =
                  v'.head hne_v' := List.head_append_of_ne_nil hne_v'
              simp only [List.flatten_cons] at hfb
              rw [← h1, ← h2]
              congr 1
            -- Show `u = u'`: neither can be a strict prefix of the other!
            have hu_eq : u = u' := by
              simp only [List.flatten_cons] at hfa
              rcases lt_trichotomy u.length u'.length with hlt | heq_len | hgt
              · exfalso
                have hpref : u <+: u' := by
                  have h1 := congrArg (List.take u.length) hfa
                  rw [List.take_left] at h1
                  have h2 : (u' ++ as₁'.flatten).take u.length = u'.take u.length :=
                    List.take_append_of_le_length (le_of_lt hlt)
                  rw [h2] at h1
                  rw [h1]
                  exact List.take_prefix u.length u'
                obtain ⟨w, hw⟩ := hpref
                have hne_w : w ≠ [] := by
                  intro h; subst h; simp at hw; subst hw; omega
                rw [← hw, List.append_assoc, List.append_cancel_left_eq] at hfa
                let z := w.head hne_w
                have hz_w : z ∈ w := List.head_mem hne_w
                have hz_u' : z ∈ u' := hw ▸ List.mem_append_right u hz_w
                have hz_as₁ : z ∈ as₁.flatten := hfa ▸ List.mem_append_left _ hz_w
                have hz_inter : z ∈ interact as₁ bs₁ :=
                  (mem_interact_iff as₁ bs₁ z).mpr (Or.inl hz_as₁)
                have h1 : v.head hne_v < z := hpwa.2.1.2.2 (v.head hne_v) (List.head_mem hne_v) z hz_inter
                have h2 : z < v'.head hne_v' :=
                  (listLT_append_right.mp hpwb.2.2).1 z hz_u' (v'.head hne_v') (List.head_mem hne_v')
                rw [hvb_eq] at h1
                omega
              · exact (List.append_inj hfa heq_len).1
              · exfalso
                have hpref : u' <+: u := by
                  have h1 := congrArg (List.take u'.length) hfa.symm
                  rw [List.take_left] at h1
                  have h2 : (u ++ as₁.flatten).take u'.length = u.take u'.length :=
                    List.take_append_of_le_length (le_of_lt hgt)
                  rw [h2] at h1
                  rw [h1]
                  exact List.take_prefix u'.length u
                obtain ⟨w, hw⟩ := hpref
                have hne_w : w ≠ [] := by
                  intro h; subst h; simp at hw; subst hw; omega
                rw [← hw, List.append_assoc, List.append_cancel_left_eq] at hfa
                let z := w.head hne_w
                have hz_w : z ∈ w := List.head_mem hne_w
                have hz_u : z ∈ u := hw ▸ List.mem_append_right u' hz_w
                have hz_as₁' : z ∈ as₁'.flatten := hfa.symm ▸ List.mem_append_left _ hz_w
                have hz_inter' : z ∈ interact as₁' bs₁' :=
                  (mem_interact_iff as₁' bs₁' z).mpr (Or.inl hz_as₁')
                have h1 : v'.head hne_v' < z :=
                  hpwb.2.1.2.2 (v'.head hne_v') (List.head_mem hne_v') z hz_inter'
                have h2 : z < v.head hne_v :=
                  (listLT_append_right.mp hpwa.2.2).1 z hz_u (v.head hne_v) (List.head_mem hne_v)
                rw [hvb_eq] at h2
                omega
            subst hu_eq
            have hfa₁ : as₁.flatten = as₁'.flatten := by
              simp only [List.flatten_cons] at hfa
              exact List.append_cancel_left hfa
            -- Now show `v = v'`!
            have hv_eq : v = v' := by
              cases as₁ with
              | nil =>
                cases as₁' with
                | nil =>
                  cases bs₁ with
                  | nil =>
                    cases bs₁' with
                    | nil => simpa using hfb
                    | cons _ _ => simp at hlenb
                  | cons _ _ => simp at hba
                | cons _ _ => simp at hlena
              | cons u₂ as₂ =>
                cases as₁' with
                | nil => simp at hlena
                | cons u₂' as₂' =>
                  have hne_u₂ : u₂ ≠ [] := hnea u₂ (List.mem_cons_of_mem _ List.mem_cons_self)
                  have hne_u₂' : u₂' ≠ [] := hnea' u₂' (List.mem_cons_of_mem _ List.mem_cons_self)
                  have hu₂_eq : u₂.head hne_u₂ = u₂'.head hne_u₂' := by
                    have h1 : (u₂ ++ as₂.flatten).head (List.append_ne_nil_of_left_ne_nil hne_u₂ _) =
                        u₂.head hne_u₂ := List.head_append_of_ne_nil hne_u₂
                    have h2 : (u₂' ++ as₂'.flatten).head (List.append_ne_nil_of_left_ne_nil hne_u₂' _) =
                        u₂'.head hne_u₂' := List.head_append_of_ne_nil hne_u₂'
                    simp only [List.flatten_cons] at hfa₁
                    rw [← h1, ← h2]
                    congr 1
                  -- Notice `u₂.head ∈ interact (u₂ :: as₂) bs₁` and `u₂'.head ∈ interact (u₂' :: as₂') bs₁'`
                  have hu₂_mem : u₂.head hne_u₂ ∈ interact (u₂ :: as₂) bs₁ :=
                    (mem_interact_iff _ _ _).mpr (Or.inl (by simp [List.head_mem hne_u₂]))
                  have hu₂'_mem : u₂'.head hne_u₂' ∈ interact (u₂' :: as₂') bs₁' :=
                    (mem_interact_iff _ _ _).mpr (Or.inl (by simp [List.head_mem hne_u₂']))
                  -- In `interact (u₂ :: as₂) bs₁`, `u₂` comes BEFORE `bs₁`, so `u₂.head < every elem of bs₁.flatten`!
                  have hu₂_lt_bs₁ : ∀ z ∈ bs₁.flatten, u₂.head hne_u₂ < z := by
                    intro z hz
                    cases bs₁ with
                    | nil => simp at hz
                    | cons v₂ bs₂ =>
                      have hpw := hpwa.2.1.2.1
                      simp only [interact, List.append_assoc, pairwise_lt_append] at hpw
                      have hz_mem : z ∈ v₂ ++ interact as₂ bs₂ := by
                        simp only [List.flatten_cons, List.mem_append] at hz
                        rcases hz with h | h
                        · exact List.mem_append_left _ h
                        · exact List.mem_append_right _ ((mem_interact_iff _ _ _).mpr (Or.inr h))
                      exact hpw.2.2 (u₂.head hne_u₂) (List.head_mem hne_u₂) z hz_mem
                  have hu₂'_lt_bs₁' : ∀ z ∈ bs₁'.flatten, u₂'.head hne_u₂' < z := by
                    intro z hz
                    cases bs₁' with
                    | nil => simp at hz
                    | cons v₂' bs₂' =>
                      have hpw := hpwb.2.1.2.1
                      simp only [interact, List.append_assoc, pairwise_lt_append] at hpw
                      have hz_mem : z ∈ v₂' ++ interact as₂' bs₂' := by
                        simp only [List.flatten_cons, List.mem_append] at hz
                        rcases hz with h | h
                        · exact List.mem_append_left _ h
                        · exact List.mem_append_right _ ((mem_interact_iff _ _ _).mpr (Or.inr h))
                      exact hpw.2.2 (u₂'.head hne_u₂') (List.head_mem hne_u₂') z hz_mem
                  simp only [List.flatten_cons] at hfb
                  rcases lt_trichotomy v.length v'.length with hlt | heq_len | hgt
                  · exfalso
                    have hpref : v <+: v' := by
                      have h1 := congrArg (List.take v.length) hfb
                      rw [List.take_left] at h1
                      have h2 : (v' ++ bs₁'.flatten).take v.length = v'.take v.length :=
                        List.take_append_of_le_length (le_of_lt hlt)
                      rw [h2] at h1
                      rw [h1]
                      exact List.take_prefix v.length v'
                    obtain ⟨w, hw⟩ := hpref
                    have hne_w : w ≠ [] := by intro h; subst h; simp at hw; subst hw; omega
                    rw [← hw, List.append_assoc, List.append_cancel_left_eq] at hfb
                    let z := w.head hne_w
                    have hz_w : z ∈ w := List.head_mem hne_w
                    have hz_v' : z ∈ v' := hw ▸ List.mem_append_right v hz_w
                    have hz_bs₁ : z ∈ bs₁.flatten := hfb ▸ List.mem_append_left _ hz_w
                    have h1 : u₂.head hne_u₂ < z := hu₂_lt_bs₁ z hz_bs₁
                    have h2 : z < u₂'.head hne_u₂' := hpwb.2.1.2.2 z hz_v' _ hu₂'_mem
                    rw [hu₂_eq] at h1
                    omega
                  · exact (List.append_inj hfb heq_len).1
                  · exfalso
                    have hpref : v' <+: v := by
                      have h1 := congrArg (List.take v'.length) hfb.symm
                      rw [List.take_left] at h1
                      have h2 : (v ++ bs₁.flatten).take v'.length = v.take v'.length :=
                        List.take_append_of_le_length (le_of_lt hgt)
                      rw [h2] at h1
                      rw [h1]
                      exact List.take_prefix v'.length v
                    obtain ⟨w, hw⟩ := hpref
                    have hne_w : w ≠ [] := by intro h; subst h; simp at hw; subst hw; omega
                    rw [← hw, List.append_assoc, List.append_cancel_left_eq] at hfb
                    let z := w.head hne_w
                    have hz_w : z ∈ w := List.head_mem hne_w
                    have hz_v : z ∈ v := hw ▸ List.mem_append_right v' hz_w
                    have hz_bs₁' : z ∈ bs₁'.flatten := hfb.symm ▸ List.mem_append_left _ hz_w
                    have h1 : u₂'.head hne_u₂' < z := hu₂'_lt_bs₁' z hz_bs₁'
                    have h2 : z < u₂.head hne_u₂ := hpwa.2.1.2.2 z hz_v _ hu₂_mem
                    rw [hu₂_eq] at h2
                    omega
            subst hv_eq
            have hfb₁ : bs₁.flatten = bs₁'.flatten := by
              simp only [List.flatten_cons] at hfb
              exact List.append_cancel_left hfb
            have hrec := ih (as₁.length + bs₁.length) (by simp at hsum; omega) as₁ as₁' bs₁ bs₁' rfl
              hfa₁ hfb₁
              (fun w hw => hnea w (List.mem_cons_of_mem _ hw))
              (fun w hw => hneb w (List.mem_cons_of_mem _ hw))
              (fun w hw => hnea' w (List.mem_cons_of_mem _ hw))
              (fun w hw => hneb' w (List.mem_cons_of_mem _ hw))
              hpwa.2.1.2.1 hpwb.2.1.2.1
              (by simpa using hba) (by simpa using hab)
              (by simpa using hlena) (by simpa using hlenb)
            exact ⟨congrArg (List.cons u) hrec.1, congrArg (List.cons v) hrec.2⟩

/-- **Uniqueness of interaction scheme** (`FormBody_unique`):
For `kb ≤ ka ≤ kb + 1`, `xs` and `ys` uniquely determine `zs`. -/
lemma FormBody_unique {ka kb : ℕ} {xs ys zs zs' : List ℕ}
    (hba : kb ≤ ka) (hab : ka ≤ kb + 1)
    (h1 : FormBody ka kb xs ys zs) (h2 : FormBody ka kb xs ys zs') :
    zs = zs' := by
  obtain ⟨_, a, as, b, bs, hxs, hys, hnea, hneb, hka, hkb, hzs, hpw⟩ := h1
  obtain ⟨_, a', as', b', bs', hxs', hys', hnea', hneb', hka', hkb', hzs', hpw'⟩ := h2
  -- Extract `Pairwise (· < ·)` on `interact (a :: as) (b :: bs) = a ++ b ++ interact as bs`.
  have hpw_i1 : (interact (a :: as) (b :: bs)).Pairwise (· < ·) := by
    rw [hzs] at hpw
    simp only [List.append_assoc, pairwise_lt_append] at hpw
    rw [interact, List.append_assoc]
    refine pairwise_lt_append.mpr ⟨hpw.2.1.1, ?_, ?_⟩
    · exact pairwise_lt_append.mpr ⟨hpw.2.1.2.1.2.1.1, hpw.2.1.2.1.2.1.2.1, hpw.2.1.2.1.2.1.2.2⟩
    · exact (listLT_append_right.mp hpw.2.1.2.2).2
  have hpw_i2 : (interact (a' :: as') (b' :: bs')).Pairwise (· < ·) := by
    rw [hzs'] at hpw'
    simp only [List.append_assoc, pairwise_lt_append] at hpw'
    rw [interact, List.append_assoc]
    refine pairwise_lt_append.mpr ⟨hpw'.2.1.1, ?_, ?_⟩
    · exact pairwise_lt_append.mpr ⟨hpw'.2.1.2.1.2.1.1, hpw'.2.1.2.1.2.1.2.1, hpw'.2.1.2.1.2.1.2.2⟩
    · exact (listLT_append_right.mp hpw'.2.1.2.2).2
  have ⟨ha_eq, hb_eq⟩ := interaction_scheme_unique_aux ((a :: as).length + (b :: bs).length)
    (a :: as) (a' :: as') (b :: bs) (b' :: bs') rfl
    (hxs.symm.trans hxs') (hys.symm.trans hys')
    hnea hneb hnea' hneb' hpw_i1 hpw_i2
    (by omega) (by omega) (by omega) (by omega)
  simp only [List.cons.injEq] at ha_eq hb_eq
  rcases ha_eq with ⟨rfl, rfl⟩
  rcases hb_eq with ⟨rfl, rfl⟩
  rw [hzs, hzs']

/-- **Injectivity of interaction scheme** (`FormBody_injective`):
For fixed `(ka, kb)`, `zs` uniquely determines `xs` and `ys`. -/
lemma FormBody_injective {ka kb : ℕ} {xs ys xs' ys' zs : List ℕ}
    (h1 : FormBody ka kb xs ys zs) (h2 : FormBody ka kb xs' ys' zs) :
    xs = xs' ∧ ys = ys' := by
  obtain ⟨_, a, as, b, bs, hxs, hys, _, _, hka, hkb, hzs, _⟩ := h1
  obtain ⟨_, a', as', b', bs', hxs', hys', _, _, hka', hkb', hzs', _⟩ := h2
  have heq : accLengths 0 (a :: as) ++ a ++ accLengths 0 (b :: bs) ++ b ++ interact as bs =
      accLengths 0 (a' :: as') ++ a' ++ accLengths 0 (b' :: bs') ++ b' ++ interact as' bs' :=
    hzs.symm.trans hzs'
  simp only [List.append_assoc] at heq
  have hc_len : (accLengths 0 (a :: as)).length = (accLengths 0 (a' :: as')).length := by
    rw [accLengths_length, accLengths_length, hka, hka']
  have ⟨hc_eq, hrest1⟩ := List.append_inj heq hc_len
  have ha_lens : (a :: as).map List.length = (a' :: as').map List.length :=
    accLengths_eq_imp_lengths_eq 0 (a :: as) (a' :: as') hc_eq
  simp only [List.map_cons, List.cons.injEq] at ha_lens
  have ⟨ha_eq, hrest2⟩ := List.append_inj hrest1 ha_lens.1
  have hd_len : (accLengths 0 (b :: bs)).length = (accLengths 0 (b' :: bs')).length := by
    rw [accLengths_length, accLengths_length, hkb, hkb']
  have ⟨hd_eq, hrest3⟩ := List.append_inj hrest2 hd_len
  have hb_lens : (b :: bs).map List.length = (b' :: bs').map List.length :=
    accLengths_eq_imp_lengths_eq 0 (b :: bs) (b' :: bs') hd_eq
  simp only [List.map_cons, List.cons.injEq] at hb_lens
  have ⟨hb_eq, hrest4⟩ := List.append_inj hrest3 hb_lens.1
  have ⟨has_eq, hbs_eq⟩ := interact_eq_imp_eq_of_lengths_eq ha_lens.2 hb_lens.2 hrest4
  subst ha_eq; subst hb_eq; subst has_eq; subst hbs_eq
  exact ⟨hxs.trans hxs'.symm, hys.trans hys'.symm⟩

/-- **Larson's Lemma 3.11 (Thinness)**:
If `FormBody ka kb xs ys zs` and `FormBody ka kb xs' ys' zs'` and `InitSeg zs.toFinset zs'.toFinset`,
then `zs = zs'`. -/
lemma FormBody_prefix_eq {ka kb : ℕ} {xs ys zs xs' ys' zs' : List ℕ}
    (h1 : FormBody ka kb xs ys zs) (h2 : FormBody ka kb xs' ys' zs')
    (hpref : zs <+: zs') : zs = zs' := by
  obtain ⟨_, a, as, b, bs, _, _, _, _, hka, hkb, hzs, _⟩ := h1
  obtain ⟨_, a', as', b', bs', _, _, _, _, hka', hkb', hzs', _⟩ := h2
  obtain ⟨rem, hrem⟩ := hpref
  have heq : (accLengths 0 (a :: as) ++ a ++ accLengths 0 (b :: bs) ++ b ++ interact as bs) ++ rem =
      accLengths 0 (a' :: as') ++ a' ++ accLengths 0 (b' :: bs') ++ b' ++ interact as' bs' := by
    rw [← hzs, ← hzs', hrem]
  simp only [List.append_assoc] at heq
  have hc_len : (accLengths 0 (a :: as)).length = (accLengths 0 (a' :: as')).length := by
    rw [accLengths_length, accLengths_length, hka, hka']
  have ⟨hc_eq, hrest1⟩ := List.append_inj heq hc_len
  have ha_lens : (a :: as).map List.length = (a' :: as').map List.length :=
    accLengths_eq_imp_lengths_eq 0 (a :: as) (a' :: as') hc_eq
  simp only [List.map_cons, List.cons.injEq] at ha_lens
  have ⟨_, hrest2⟩ := List.append_inj hrest1 ha_lens.1
  have hd_len : (accLengths 0 (b :: bs)).length = (accLengths 0 (b' :: bs')).length := by
    rw [accLengths_length, accLengths_length, hkb, hkb']
  have ⟨hd_eq, _⟩ := List.append_inj hrest2 hd_len
  -- Now `zs` and `zs'` have the exact same total length!
  have hlen_a : (a :: as).flatten.length = (a' :: as').flatten.length := by
    have h1 := accLengths_getLast 0 a as
    have h2 := accLengths_getLast 0 a' as'
    simp only [Nat.zero_add] at h1 h2
    rw [← h1, ← h2]
    congr 1
  have hlen_b : (b :: bs).flatten.length = (b' :: bs').flatten.length := by
    have h1 := accLengths_getLast 0 b bs
    have h2 := accLengths_getLast 0 b' bs'
    simp only [Nat.zero_add] at h1 h2
    rw [← h1, ← h2]
    congr 1
  have hlen_zs : zs.length = zs'.length := by
    rw [hzs, hzs']
    simp only [List.length_append, accLengths_length, interact_length, hka, hka', hkb, hkb']
    have ha1 : a.length + as.flatten.length = (a :: as).flatten.length := by simp
    have ha2 : a'.length + as'.flatten.length = (a' :: as').flatten.length := by simp
    have hb1 : b.length + bs.flatten.length = (b :: bs).flatten.length := by simp
    have hb2 : b'.length + bs'.flatten.length = (b' :: bs').flatten.length := by simp
    omega
  have hrem_nil : rem = [] := by
    have := congrArg List.length hrem
    rw [List.length_append, hlen_zs] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hrem_nil, List.append_nil] at hrem
  exact hrem

/-- The family of finite sets `{zs.toFinset | FormBody (kaOfForm l) (kbOfForm l) xs ys zs}`
is a `Thin` family of finite subsets of `ℕ` (Larson's Lemma 3.11). -/
def formFamily (l : ℕ) : Set (Finset ℕ) :=
  {s | ∃ xs ys zs, FormBody (kaOfForm l) (kbOfForm l) xs ys zs ∧ s = zs.toFinset}

lemma thin_formFamily (l : ℕ) : Thin (formFamily l) := by
  rintro s ⟨xs, ys, zs, h1, rfl⟩ t ⟨xs', ys', zs', h2, rfl⟩ hseg
  have hpw1 : zs.Pairwise (· < ·) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpw⟩ := h1; exact hpw
  have hpw2 : zs'.Pairwise (· < ·) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpw⟩ := h2; exact hpw
  have hpref : zs <+: zs' := prefix_of_pairwise_lt_initSeg hpw1 hpw2 hseg
  have heq : zs = zs' := FormBody_prefix_eq h1 h2 hpref
  rw [heq]

/-- `FormPair l xs ys` means `(xs, ys)` has interaction scheme of form `l ≥ 1`. -/
def FormPair (l : ℕ) (xs ys : List ℕ) : Prop :=
  1 ≤ l ∧ ∃ zs, FormBody (kaOfForm l) (kbOfForm l) xs ys zs

/-- The canonical interaction scheme `interScheme l xs ys` (defined via `Classical.choose`). -/
noncomputable def interScheme (l : ℕ) (xs ys : List ℕ) : List ℕ :=
  if h : FormPair l xs ys then Classical.choose h.2 else []

lemma formBody_interScheme {l : ℕ} {xs ys : List ℕ} (h : FormPair l xs ys) :
    FormBody (kaOfForm l) (kbOfForm l) xs ys (interScheme l xs ys) := by
  simp only [interScheme, h, ↓reduceDIte]
  exact Classical.choose_spec h.2

lemma interScheme_eq_of_formBody {l : ℕ} {xs ys zs : List ℕ} (hl : 1 ≤ l)
    (h : FormBody (kaOfForm l) (kbOfForm l) xs ys zs) :
    interScheme l xs ys = zs := by
  have hp : FormPair l xs ys := ⟨hl, zs, h⟩
  exact FormBody_unique (kbOfForm_le_kaOfForm l) (kaOfForm_le_kbOfForm_succ l)
    (formBody_interScheme hp) h

lemma interScheme_toFinset_mem_formFamily {l : ℕ} {xs ys : List ℕ} (h : FormPair l xs ys) :
    (interScheme l xs ys).toFinset ∈ formFamily l :=
  ⟨xs, ys, interScheme l xs ys, formBody_interScheme h, rfl⟩

lemma interScheme_injective {l : ℕ} {xs ys xs' ys' : List ℕ}
    (h1 : FormPair l xs ys) (h2 : FormPair l xs' ys')
    (heq : (interScheme l xs ys).toFinset = (interScheme l xs' ys').toFinset) :
    xs = xs' ∧ ys = ys' := by
  have hb1 := formBody_interScheme h1
  have hb2 := formBody_interScheme h2
  have hpw1 : (interScheme l xs ys).Pairwise (· < ·) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpw⟩ := hb1; exact hpw
  have hpw2 : (interScheme l xs' ys').Pairwise (· < ·) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpw⟩ := hb2; exact hpw
  have hlist : interScheme l xs ys = interScheme l xs' ys' :=
    eq_of_pairwise_lt_toFinset_eq hpw1 hpw2 heq
  rw [hlist] at hb1
  exact FormBody_injective hb1 hb2

end Erdos590Larson
