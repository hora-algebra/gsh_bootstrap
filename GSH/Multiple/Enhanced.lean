module

public import GSH.Multiple.Tables

@[expose] public section

/-!
An ordinary preliminary layout with simultaneous proposal and table
options for every index, and extra requestable fields of size l+2.
-/

set_option autoImplicit false
namespace GSH.Multiple
open Count Signals Stages
variable {P C D W : Type} {l k : Nat} {δ : Int}

structure Enhanced (P C W D : Type) (δ : Int) (k : Nat) (main : P) where
  G : Layout C D δ k
  prop : G.T → P → PropList C G.A.l
  extra : G.T → PropList W G.A.l
  count : G.T → P → Table C G.A.l
  prop_main : ∀ t, prop t main=G.A.prop t
  count_main : ∀ t, count t main=G.A.table t
  cover : ∀ (a : Data C D G.cyc.m) (g : P → PropList C G.A.l) (e : PropList W G.A.l)
    (p : Multi P C G.A.l) (js : List G.J), js.length ≤ k →
    ∃ t, G.A.data t=a ∧ prop t=g ∧ extra t=e ∧
      (∀ r, count t r=want (p r) (G.A.bits t)) ∧ (∀ j ∈ js, G.A.bits t j=false)

theorem enhanced (hp : Listed P) (hc : Listed C) (hw : Listed W) (hd : Listed D)
    (hδ : 0 ≤ δ) (k : Nat) (main : P) : Nonempty (Enhanced P C W D δ k main) := by
  obtain ⟨cyc⟩ := Cyclic.separated_exists hc δ hδ
  obtain ⟨pal⟩ := palette hc hδ
  obtain ⟨A⟩ := many hp hc hw (data_listed hc hd cyc.m) k
  exact ⟨⟨hc,hδ,cyc,pal,A.atIndex main⟩,A.prop,A.extra,A.count,
    fun t => rfl,fun t => rfl,A.cover⟩

end GSH.Multiple
