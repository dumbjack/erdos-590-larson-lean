module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Ordinal.Exponential

@[expose] public section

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

namespace Erdos590

/--
Let `m` be a finite cardinal `< ω`. Let `α` be the infinite ordinal `ω ^ ω`.
Milner proved that for any red/blue coloring of the edges of `K_α`, there is either a
red `K_α` or a blue `K_m`. A shorter proof was found by Larson (1973).
-/
theorem erdos_590.variants.finite_cardinal (m : ℕ) :
    OrdinalCardinalRamsey (ω ^ ω) (ω ^ ω) m := by
  sorry

end Erdos590
