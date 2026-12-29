module

public import GSH.Mixed.Shift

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

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}


variable {i' j' : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d} {d₁ : Bid p M V}


variable {r₁ r₂ : Award}


variable {fin : F.Final} {hv : Listed V}

theorem Located.concurrent
    (h : Located J E v q S w x) (a : Located J E v r S₁ w' y)
    (tick : block (F.changed v) q=i+1)
    (tock : block (F.changed v) r=j+1)
    (old : 0<i) (l : i≤j) (no : ¬(terms J E v fin hv).laterPay i j) :
    S=S₁ ∧ x++rest v q=y++rest v r := by
  have c := a.old_birth tock old no
  have b := h.old_birth (fin:=fin) (hv:=hv) tick old
    (fun ⟨_,g,f,m⟩ => no ⟨_,g,Nat.le_trans f l,m⟩)
  by_cases u : S.first≤S₁.first
  · have s : S₁.first<q := CommonSite.is_after (w:=v) (F:=F) (by omega)
    exact h.phase.reached.no_gap (q:=x.length) fin hv a.phase.reached (h.phase.text.symm.trans a.phase.text)
      u (by rw [h.stamp];exact s) (h.waiting.quiet.down (Nat.le_add_right _ _))
  have s : S.first<r := CommonSite.is_after (w:=v) (F:=F) (by omega)
  obtain ⟨p,h₀⟩ := a.phase.reached.no_gap (q:=y.length) fin hv h.phase.reached
    (a.phase.text.symm.trans h.phase.text) (Nat.le_of_not_ge u)
    (by rw [a.stamp];exact s) (a.waiting.quiet.down (Nat.le_add_right _ _))
  exact ⟨p.symm,h₀.symm⟩

theorem Located.advance_clock
    (h : Located J E v q S w x) (a : Located J E v r S w' y)
    (tick : block (F.changed v) q=i+1)
    (tock : block (F.changed v) r=j+1)
    (k : x++rest v q=y++rest v r) :
    E.beat S.past (x++rest v q) x.length+j=
      E.beat S.past (y++rest v r) y.length+i := by
  rw [beat_read E h.phase.reached.valid,beat_read E a.phase.reached.valid,h.stamp,a.stamp,k]
  have b := h.aged h.after (Nat.le_refl _)
  have c := a.aged a.after (Nat.le_refl _)
  rw [k] at b
  omega

theorem Located.incoming
    (h : Located J E v q S w x) (e : S.first=q) :
    Clear E S (x++rest v q) (E.beat S.past (x++rest v q) x.length) := by
  rintro sign ⟨a,c,_,lo,_,k,_⟩
  rw [beat_read E h.phase.reached.valid,h.stamp,←e] at k
  exact Nat.not_le_of_gt k (Line.label_mono _ lo)


end Dossier
end
end GSH.Mixed.Cold

