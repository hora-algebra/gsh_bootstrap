module

public import GSH.Mixed.Crossing

@[expose] public section

/-!
Assembly of the raw projection, chronological engine, finite
reader, unilateral arm tests and common star. The low agreement
alternative is handled by the finite transition table because
old histories at the two ports need not literally coincide.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J L E : Type} {g : RawScale} {R : Raw α g}
variable {B : Geom.Control R} {q : Inquiry (Geom.Symbol α M D g.d) J V} {c : q.Reader}
variable {F : Rules α M D P U I K V g.d} {T : Avoider.Action α M V} {H : Interface c P}
variable {Y : Meter B} {W : Link F T H}

structure Setting (B : Geom.Control R) (F : Rules α M D P U I K V g.d) (E : Type) where
  genesis : U
  assign : Payload α D P
  birth : E → Word α → ContactMark α M V D P U K g.d

namespace Setting
variable (s : Setting B F E)

def reading (T : Avoider.Action α M V) : Reading α (State α M D P U g.d) K V E where
  root w := ⟨⟨s.genesis,B.project w T (s.assign w)⟩,F.fresh s.genesis⟩
  birth := s.birth

theorem slope (laws : Laws T) (sat : Geom.Stable T B) : (s.reading T).Slope (F.engine T) T :=
  fun w => B.project_prod (s.assign w) w laws sat

end Setting

inductive Certification (A : Type) (Y : Meter B) (W : Link F T H)
    (left right : Hand) (x z : ContactMark α M V D P U K g.d) : Prop
  | ordinary (h : (F.engine T).Justification A T left right x z)
  | aligned {t} (send : left=.low) (read : right=.low)
      (earlier : (F.engine T).LocalTrace T x t) (crossing : Crossing Y W t z)

def Literal (A : Type) (Y : Meter B) (W : Link F T H)
    (s : Setting B F E) (tests : Tests α V L E) :=
  ∀ {i l r u p w}, Contact tests R i l r u p w →
    Certification A Y W (tests.leaving l) (tests.coming r)
      ((s.reading T).start i (u++(p++w))) (s.birth r w)

variable {A : Type} {s : Setting B F E} {tests : Tests α V L E}

theorem Literal.sound (l : Literal A Y W s tests) (laws : Laws T) (setup : Prepared Y T c) :
    tests.Joint R (s.reading T) (F.engine T) T := by
  intro i h u w r p pos len inc sends pads right
  cases l (i:=i) (l:=h) (r:=r) (u:=u) (p:=w) (w:=p)
      ⟨pos,len,inc,sends,pads,right⟩ with
  | ordinary pay => exact pay.equal (F.valid laws) laws.onto
  | aligned _ _ earlier cross => exact cross.switch _ earlier laws setup

theorem Literal.graph (l : Literal A Y W s tests) (laws : Laws T) (setup : Prepared Y T c)
    (supply : tests.Supply R) :
    ∃ G : System α V E, ∃ γ : Word α → V, G.Bounded g.limit ∧
      ∀ x y w, G.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) :=
  factorization (s.slope laws setup.stable) (F.valid laws) supply (l.sound laws setup)

end
end GSH.Mixed.Hot
