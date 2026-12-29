module

public import GSH.Beacon.Weak

@[expose] public section

/-!
A simultaneous shift in all ordinary and weak comparisons. The
conclusion is valid at every physical displacement in the class.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}

theorem Need.stable {w : Need A} {m a b : Int} (h : a%m=b%m) :
    w.atCut a%m=w.atCut b%m := by
  unfold atCut
  split
  · exact congr_add rfl h
  · exact congr_sub rfl h

structure Range (p : Param) where
  L : Past p → Prop
  R : Future p → Prop
  W : Back p → Prop
  Z : Ahead p → Prop

namespace Range
variable (r : Range p) (T : Tables p)

structure Limited : Prop where
  old : Mix.Small r.L p.B
  new : Mix.Small r.R p.B
  before : Mix.Small r.W p.B
  after : Mix.Small r.Z p.B

def left (d : Int) :=
  (∀ i, r.L i → ¬Signed T i (Future.place .singleV d)) ∧
  (∀ e, r.W e → ∀ t v z, T.past (.last t v z d) e)

def right (d : Int) :=
  (∀ j, r.R j → Signed T (Past.atEnd .singleU d) j) ∧
  (∀ f, r.Z f → ∀ t u, T.tests (.first t u d) f)

def openTest (a : Int) (x : Color p) :=
  ∀ i, r.L i → ¬Signed T i (Future.place (.high x) a)
def closeTest (b : Int) (Z : Mask p) (z : Color p) :=
  ∀ j, r.R j → Signed T (Past.atEnd (.high Z z) b) j

theorem align (h : r.Limited) :
    ∃ t, ∀ d, d%T.total=t%T.total → r.left T d ∧ r.right T d := by
  obtain ⟨x,ex⟩ := T.E.cover _ (h.new.image Tables.accept)
  obtain ⟨y,ey⟩ := T.R.cover _ (h.old.image Tables.insist)
  obtain ⟨u,eu⟩ := T.U.cover _ (h.after.image Tables.allU)
  obtain ⟨v,ev⟩ := T.V.cover _ (h.before.image Tables.allV)
  have both := (h.old.image (fun i => i.ref.binary)).or (h.new.image (fun j => j.atStart.binary))
  obtain ⟨z,ez⟩ := T.S.cover _ (both.mono (by omega))
  obtain ⟨t,w⟩ := T.crt x y z u v
  refine ⟨t,?_⟩
  intro d hd
  obtain ⟨f,g,k,l,o⟩ := w d hd
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i hi
    apply T.singleV
    · rw [congr_sub (u:=i.ref.binary) k rfl]
      exact (ez _ (Or.inl ⟨i,hi,rfl⟩)).2
    · rw [Need.stable g]
      exact ey _ ⟨_,hi,rfl⟩
  · intro e he r v Z
    apply T.passedV
    rw [Need.stable o]
    exact ev _ ⟨_,he,rfl⟩
  · intro j hj
    apply T.singleU
    · rw [congr_sub (x:=j.atStart.binary) rfl k]
      exact (ez _ (Or.inr ⟨j,hj,rfl⟩)).1
    · rw [Need.stable f]
      exact ex _ ⟨_,hj,rfl⟩
  · intro a ha s w
    apply T.passedU
    rw [Need.stable l]
    exact eu _ ⟨_,ha,rfl⟩

theorem simultaneous (h : r.Limited) (a b : Int) :
    ∃ x Z z t, r.openTest T a x ∧ r.closeTest T b Z z ∧
      ∀ d, d%T.total=t%T.total → r.left T d ∧ r.right T d := by
  obtain ⟨x,l⟩ := T.avoid a h.old
  obtain ⟨Z,z,o⟩ := T.cover b h.new
  obtain ⟨t,e⟩ := r.align T h
  exact ⟨x,Z,z,t,fun i hi => (l i hi).1,fun j hj => (o j hj).1,e⟩

theorem directLeft (h : r.Limited) (a : Int) :
    ∃ x u, (∀ i, r.L i → ¬Signed T i (Future.place (.lowU x) a)) ∧
      ∀ e, r.W e → (∀ d, T.past (.first a u d) e) ∧
      (∀ b v Z, T.past (.pair a b u v Z) e) := by
  obtain ⟨x,l⟩ := T.avoid a h.old
  obtain ⟨u,ok⟩ := T.receive a h.before
  exact ⟨x,u,fun i hi => (l i hi).2,ok⟩

theorem directRight (h : r.Limited) (b : Int) :
    ∃ Z z v Y, (∀ j, r.R j → Signed T (Past.atEnd (.lowV Z z) b) j) ∧
      ∀ e, r.Z e → (∀ d, T.tests (.last b v Y d) e) ∧
      (∀ a u, T.tests (.pair a b u v Y) e) := by
  obtain ⟨Z,z,o⟩ := T.cover b h.new
  obtain ⟨v,Y,ok⟩ := T.transmit b h.after
  exact ⟨Z,z,v,Y,fun j hj => (o j hj).2,ok⟩

end Range

end
end GSH.Beacon
