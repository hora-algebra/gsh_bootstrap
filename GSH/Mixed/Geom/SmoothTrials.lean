module

public import GSH.Mixed.Geom.SmoothQueue

@[expose] public section

/-! Transfer of prior signed orders with arbitrary future answers.
A high ticket issued exactly at the current reference is retained. -/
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

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {o : Ticket p M V} {d₁ : Bid p M V} {d₂ e : EarlierOrder p M V}
    {θ : StoredOrder p M V}

namespace SmoothSite
variable (h : SmoothSite F r w v q)
include h

theorem counting (laws : Laws T) (le : k≤q) (yes : Queue.counting F w q k o e) :
    Queue.counting F v q k o e := by
  obtain ⟨atK,time,plan,debt⟩ := yes
  refine ⟨(h.same_visit le).mp atK,?_,plan,?_⟩
  · rwa [←h.same_block le,←h.same_block (Nat.le_refl _)]
  rw [debt,h.same.prod_eq laws le (Nat.le_refl _)]

theorem veto (tuned : Tuned E) (large : 10^6≤E.times.near)
    (yes : Queue.veto E w r q σ e) : Queue.veto E v r q σ e := by
  obtain ⟨role,a,c,lo,z,time,start⟩ := yes
  have lt := z.order
  have before := Nat.le_trans z.1.order (Nat.le_of_lt lt)
  rw [h.same_block before,h.same_block (Nat.le_refl _)] at time
  rw [h.same_block (Nat.le_of_lt lt),h.same_block (Nat.le_refl _)] at start
  exact ⟨role,a,c,lo,z.smooth h tuned large lo,time,start⟩

theorem submit (laws : Laws T) (prompt : F.SmoothPrompt J.S J.B)
    (large : 10^6≤E.times.near) (site : Attend (F.changed w) q)
    (after : r≤i) (lo : i≤k) (le : k≤q)
    (opened : Queue.opening E w r q i u σ e) (yes : J.all w i k=some o) :
    J.all v i k=some o := by
  by_cases slot : (E.announce w i).isSlot
  · obtain ⟨a,c,rfl,early⟩ := opened.2.2.2.2.1 slot
    have high : block (F.changed w) a.output≤block (F.changed w) c.output :=
      (F.changed w).label_mono early.1.order
    exact h.through laws prompt after (by have := early.2.1;omega) lo le yes
  have hit := ((E.visit slot).mp opened.2.2.1.1).2
  rw [J.high_visit h.first hit] at yes
  rw [J.high_visit h.second ((h.same_visit (Nat.le_trans lo le)).mp hit)]
  exact h.high (J:=J) prompt after (Archive.before_visit site opened.1) lo le yes

theorem trial_one (laws : Laws T) (prompt : F.SmoothPrompt J.S J.B)
    (voice : E.voice=F.voices U J.prompt) (tuned : Tuned E)
    (large : 10^6≤E.times.near) (site : Attend (F.changed w) q) (start : r≤q)
    (yes : Queue.table J E w r q u σ e) : Queue.table J E v r q u σ e := by
  obtain ⟨i,k,t,after,lo,le,count,clear,orig⟩ := yes
  refine ⟨i,k,t,after,lo,le,h.counting laws le count,
    fun reject => clear (h.symm.veto tuned large reject),?_⟩
  rcases orig with ⟨op,cmd⟩|⟨op,other⟩
  · exact .inl ⟨Queue.Smoothed.opening_part h site prompt voice tuned large after op,
      h.submit laws prompt large site after lo le op cmd⟩
  exact .inr ⟨Queue.Smoothed.incoming_part h site prompt voice start op,other⟩

end SmoothSite
end
end GSH.Mixed.Cold

