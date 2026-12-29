module

public import GSH.Bidding.Register

@[expose] public section

/-! Omissions count positions of raw incidences. A fixed
orientation uses any one position at most once, even when
both mated and unmated projections are in the catalogue. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
namespace Register
variable {J : Register t L} {miss : Nat → Prop} {W : Beacon.Back p → Prop} {E₀ : Ahead p → Prop}

def Crosses (J : Register t L) (s : Fin 3) (x i : Nat) :=
  ∃ a c, J.Filed a c ∧ index a c=i ∧ (a.item c).goal.sign=s ∧ a.output≤x ∧ x≤c.output

theorem sparse (J : Register t L) (s : Fin 3) (x : Nat) :
    Mix.Small (J.Crosses s x) 1 := by
  apply Mix.Small.unique
  rintro _ _ ⟨a,c,e,rfl,p,lo,hi⟩ ⟨l,m,f,rfl,r,l0,h0⟩
  rcases Nat.lt_trichotomy (index a c) (index l m) with lt|eq|lt
  · have := e.1.strict f.1 J.large lt (p.trans r.symm)
    omega
  · exact eq
  have := f.1.strict e.1 J.large lt (r.trans p.symm)
  omega

structure Lists (J : Register t L) (δ h i : Nat) (miss : Nat → Prop)
    (a c : PortRef A M V D b Aux g.d) (W : Beacon.Back p → Prop) (E₀ : Ahead p → Prop) : Prop where
  here : J.Filed a c
  localAt : distance i (J.time a.output) (Opportunity.radius h*δ)
  few : Mix.Small miss 20
  left : ∀ l m, J.Filed l m → distance i (J.time l.output) (reach h*δ) →
    m.output<a.output → ¬miss m.output → W m.back
  right : ∀ l m, J.Filed l m → distance i (J.time l.output) (reach h*δ) →
    c.output<l.output → ¬miss l.output → E₀ l.ahead

theorem Lists.cites (v : J.Lists r h i miss a c W E₀) :
    Nonempty (J.book.Cites r h i (a.item c).goal W E₀) := by
  let pred := J.Crosses (a.item c).goal.sign
  have small := v.few.bind (r:=pred) (fun x _ => J.sparse _ x)
  refine ⟨⟨index a c,v.here.real,v.here.read,by rw [J.time_at];exact v.localAt,
    _,small,?_,?_⟩⟩
  · intro j o no early
    obtain ⟨l,m,f,rfl,localAt,sign⟩ := v.here.another o
    have lt := f.1.strict v.here.1 J.large early sign.symm
    rw [f.read,(f.1.partners (by have := J.large;omega)).1]
    exact v.left _ _ f localAt lt (fun k => no
      ⟨_,k,l,m,f,rfl,sign.symm,f.1.ends.2.2,Nat.le_refl _⟩)
  intro j o no late
  obtain ⟨l,m,f,rfl,localAt,sign⟩ := v.here.another o
  have lt := v.here.1.strict f.1 J.large late sign
  rw [f.read,(f.1.partners (by have := J.large;omega)).2]
  exact v.right _ _ f localAt lt (fun k => no
    ⟨_,k,l,m,f,rfl,sign.symm,Nat.le_refl _,f.1.ends.2.2⟩)

end Register
end
end GSH.Bidding
