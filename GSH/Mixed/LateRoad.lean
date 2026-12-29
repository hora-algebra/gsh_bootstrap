module

public import GSH.Mixed.Road

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}


theorem line_eq {P Q : Line} (st : P.bound=Q.bound)
    (si : ∀ i, P.site i=Q.site i) (po : ∀ i, P.post i=Q.post i)
    (th : ∀ i, P.theta i=Q.theta i) (de : P.delay=Q.delay) :
    P=Q := by
  have e := funext si
  have f := funext po
  have g := funext th
  clear si po th
  cases P
  cases Q
  simp at st e f g de
  simp [st,e,f,g,de]

namespace Late
variable {l l' : Nat} (h : Late F t t' l l')
include h

theorem thetaShift (eq : i+l'=i'+l) (pos : l+2*s.δ≤i) :
    (F.line t).theta i+l'=(F.line t').theta i'+l := by
  have := F.space.large
  have e : ((F.line t).suffix l).theta (i-l)=((F.line t').suffix l').theta (i-l) :=
    h.suffix.shield.toParallel.theta (P:=F.P) (o:=F.o t) (o':=F.o t') rfl rfl
      h.suffix.rel (by omega)
  rw [show i=l+(i-l) by omega,show i'=l'+(i-l) by omega,Line.theta_suffix,
    Line.theta_suffix,e]
  omega

theorem road (eq : r+l'=r'+l) (pos : l+2*s.δ≤r) (live : r≤(F.line t).bound) :
    Road (F.line t) (F.line t') r r' := by
  have stop : (F.line t).bound+l'=(F.line t').bound+l := h.stop
  refine ⟨live,by omega,line_eq ?_ (fun i => h.site (by omega) (by omega))
    (fun i => h.post (by omega) (by omega)) ?_ rfl⟩
  · simp only [Line.suffix];omega
  intro i
  have := h.thetaShift (i:=r+i) (i':=r'+i) (by omega) (by omega)
  simp only [Line.suffix];omega

end Late
end
end GSH.Mixed.Cold

