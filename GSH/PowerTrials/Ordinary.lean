module

public import GSH.PowerTrials.Input

@[expose] public section

/-!
The arithmetic trial fits the chosen row of the mixed pulse.
Only the ordinary late family depends on the offset.
-/
set_option autoImplicit false
namespace GSH.PowerTrials
open Pinning Pulse Stages Physical High
open Pinning.Assembly
variable {A M V E C H : Type} {T : Avoider.Action A M V}
    {K : Kit T C} {P : Config E K.n K.τ}
    {j : P.J} {X : Input K P j} {B : Assembly P A K.k}
    {veto display : Int → Prop} {z : Int}
    {q : Family K.n} {c : Pulse.Offer C V} {f : Line A}
    {R : Rule C V H M K.n} {b : P.B} {u x y o : Int}
    {i : Fin P.copies} {t : B.F.Tag}

namespace Plan
variable {a : Plan X B R c f z q} {D : B.Draft z (.ordinary q) j b u}
    {p : Point B z} {W : Protection B veto display}

noncomputable def order (a : Plan X B R c f z q) (D : B.Draft z (.ordinary q) j b u)
    (p : Point B z) (W : Protection B veto display) (o : Int) : Request D where
  e := X.put (a.data o) none
  early := X.earlier _ _
  hint := q.h
  fit := fun _ h => congrArg Family.h (Role.ordinary.inj h)
  word := a.cert
  good := by
    intro r eq
    have := Role.ordinary.inj eq
    subst r
    exact a.short
  tail := p.tail
  mode := p.mode
  bounds := p.bounds
  spare := W.spare
  keys := W.keys
  few := W.few

theorem uses (a : Plan X B R c f z q) (D : B.Draft z (.ordinary q) j b u)
    (p : Point B z) (W : Protection B veto display) (o : Int) :
    (order a D p W o).Uses W :=
  ⟨rfl,rfl⟩

theorem fit (g : (order a D p W o).Issued i t x y) (off : B.F.offset t=o) :
    (core X B).Fits a o t := by
  refine ⟨congrArg Prod.fst g.1.1,?_,g.2.2.2.1 q rfl,off⟩
  change X.get (B.F.info t).2=_
  rw [g.1.1]
  exact X.data _ _

theorem usable (g : (order a D p W o).Issued i t x y) (off : B.F.offset t=o) :
    (core X B).left t x (cut f 0 x) ∧ ∀ h, Mix.Period.Same 0 (30*B.F.N) (shift f x) h →
      (core X B).right t h y ∧
       ∀ r, 10*B.F.N≤r → r≤24*B.F.N →
       ∀ s, (core X B).answers R t h y r s →
         Compatible T c ((core X B).out R f z (x+r)) s :=
  (core X B).usable (fit g off) g.1.2.2.1 g.1.2.2.2.1 g.1.2.2.2.2

theorem late (a : Plan X B R c f z q) (D : B.Draft z (.ordinary q) j b u)
    (p : Point B z) (W : Protection B veto display) {α : Int}
    (h : q.late=true) (d : Digit P.D α) (i : Fin P.copies) :
    ∃ t x y, (order a D p W (α+P.D*D.value)).Issued i t x y ∧
      (∀ w, veto w → ¬B.marked w t.1) ∧ B.Aphase t.1=α ∧
      B.F.offset t=α+P.D*D.value := by
  obtain ⟨t,x,y,g,clear,ph,off⟩ := (uses a D p W (α+P.D*D.value)).passive d i
  exact ⟨t,x,y,g,clear,ph,off q rfl h⟩

theorem early (h : q.late=false) (g : (order a D p W 0).Issued i t x y) :
    B.F.offset t=0 :=
  ((B.F.left g.1.2.2.1).2.2 q (congrArg Prod.fst g.1.1)).1 h

theorem active (a : Plan X B R c f z q) (D : B.Draft z (.ordinary q) j b u)
    (p : Point B z) (W : Protection B veto display)
    (h : q.late=false) (v : Fin P.d) :
    ∃ l, ∀ i : Fin P.copies, ∃ S : (order a D p W 0).Sweep l i v,
      ∀ w, veto w → ¬B.marked w S.t := by
  apply (uses a D p W 0).active _ v
  exact congrArg Role.ordinary (show q=⟨q.h,false⟩ by cases q; simp_all)

end Plan
end GSH.PowerTrials

