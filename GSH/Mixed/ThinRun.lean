module

public import GSH.Mixed.Diameter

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

namespace Dossier

open GSH.Control
variable {Θ η : Nat}


structure Bounds (p : Param) (M : Scales) (Θ η : Nat) : Prop where
  width : 2*Θ+401≤M.c
  room : 5*M.K+2*Θ+η+1<p.L.k

theorem Entire.thin {M₀ : Scales} (fin : F.Final) (hv : Listed V) (k : Reserves J)
    (h : Entire J E v) (e : Bounds p M₀ Θ η) :
    Thinning M₀ (unsafeAt J E v Θ η) (markedAt F v) := by
  have a := e.width
  have b := e.room
  constructor
  · rintro x ⟨u,⟨_,_,_,_,_,d⟩,z,_⟩
    have := d.reserve k
    omega
  · rintro x y ⟨u,f,l,r⟩ ⟨v,g,m,n⟩ s t
    have := f.tight fin hv k g (by omega) (by omega)
    omega
  · rintro x y ⟨i,mi,e⟩ ⟨j,mj,w⟩ l
    have k' : i<j := by
      apply Nat.lt_of_not_ge
      intro z
      have h : block (F.changed v) j≤block (F.changed v) i := Line.label_mono _ z
      omega
    have := (h.paid mj).spaced k (.inr mi) k'
    omega
  rintro x ⟨i,mi,c⟩
  exact ⟨_,(h.paid mi).event,by omega,by omega⟩

theorem Located.safe (l : Located J E v q S w x)
    (ok : ¬Fire J E v Θ η (block (F.changed v) q)) :
    S.Pending J E (x++rest v q) (x.length+1) := by

  apply l.waiting.quiet.pending (Θ:=Θ) (η:=η)
  intro i
  rw [poll_start,Nat.add_sub_cancel]
  exact fun h => ok ⟨_,l.event h,Nat.le_refl _,Nat.le_add_right _ _⟩

theorem Located.free_of_hits (l : Located J E v q S w x)
    (ok : ¬Fire J E v Θ η (block (F.changed v) q))
    (arr : S.Granted J E (x++rest v q) i j d₀)
    (gen : d₀.plan.aim.general)
    (near : E.beat S.past (x++rest v q) j≤E.beat S.past (x++rest v q) x.length+Θ) :
    False := by
  have t := Nat.le_of_not_gt (l.waiting.quiet arr)
  have z := E.steady S.past (x++rest v q) (Nat.le_trans (Nat.le_add_right _ _) t)
  exact ok ⟨_,l.event (arr.hazard gen (by omega) near z),Nat.le_refl _,Nat.le_add_right _ _⟩


end Dossier
end
end GSH.Mixed.Cold

