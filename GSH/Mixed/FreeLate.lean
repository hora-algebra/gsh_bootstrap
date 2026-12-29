module

public import GSH.Mixed.CarryTrace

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

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l l' r' q' i' j' : Nat}

variable {action : HAction p M V}

namespace FreeSeat
variable (h : FreeSeat J E v q S w x i j action)
include h

theorem transfer
    (cut : Canonical y) (later : Late F (erase v) (erase (S₁.script (y++rest v q))) l l')
    (early : S₁.first≤l') (eq : q+l'=S₁.first+headAt y+l)
    (far : (F.line (erase v)).clock s.δ l+1002*s.δ+100*(p.hist*s.δ) ≤
      (F.line (erase v)).clock s.δ q)
    (k r : Nat) (typed : Archive.Typed E) (ok : Equipped J E)
    (time : E.radius+1≤p.hist) (size : 22≤p.hist)
    (laws : Laws T) (res : Reserves J) (age : p.hist≤p.L.k) (e : V) :
    S.value J E (x++rest v q) e=(S₁.highAdvance F action k r y (rest v q)).value
      J E (rest v q) (T.act e (Tape.prod T x)) := by
  let D : RegisterState α M V D₀ b Aux g.d := initial _ _ _ _ _ _
  have z := (F.measured _ later.old).pos
  have bound := h.route.upper (F.measured _ later.old)
  have a := later.deep (i:=i) (by omega)
  have low : D.first<i := by change 0<i;omega
  have can : Canonical (prior v q) := (FirstGap.valid h.in_text).2
  have pre : erase D.past++prior v q=prior v q := rfl
  have atQ := h.reach pre
  have start : erase (D.script (prior v q++rest v q))=erase v := by
    rw [prior_rest];exact returns _

  rw [h.landing pre can low k r typed ok.calibrated time size laws res age e]
  have trace := h.ranks D.first low
  obtain ⟨i',j',u,w,same⟩ := later.send a eq early trace
  have perm : Almanac.permitted L (D.script (prior v q++rest v q)) := by
    rw [Almanac.permitted,start];exact later.old
  rw [←atQ,←start] at trace
  have here := imprinted (action:=action) can perm h.noPost trace k r
  have there := imprinted (S:=S₁) (action:=action) cut later.new h.noPost same k r
  have post : Late F
      (erase ((D.highAdvance F action k r (prior v q) (rest v q)).script (rest v q)))
      (erase ((S₁.highAdvance F action k r y (rest v q)).script (rest v q))) l l' := by
    rw [highAdvance_full,highAdvance_full,start]
    exact later
  have jn := here.join there post u w (by rw [highAdvance_first,highAdvance_first,atQ];exact eq)
    (by rw [highAdvance_full,start];omega)
    (by rw [highAdvance_full];have := later.discrepancy u (by omega);omega)
    time size
  exact jn.value ok _
end FreeSeat

end Dossier
end
end GSH.Mixed.Cold

