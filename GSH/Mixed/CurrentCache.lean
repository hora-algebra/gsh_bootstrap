module

public import GSH.Mixed.Filled

@[expose] public section

/-!
Exact description of a V-owner's initial table by the positions on
the actual trajectory. This also controls the younger entries when
the older V pays at a point of the default orbit.
-/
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


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)}

theorem captured (S : RegisterState α M V D₀ b Aux g.d) :
    Register.capture p.L S.table=S.cache := by
  funext a
  rw [table,Register.capture,Register.reveal,dite_eq_left a.isLt]
  cases h : S.cache a <;> rfl

theorem trimmed_after
    (a : (S.advance F t j z₀).start.owner=some (Parent p age letter price))
    (b : (S.advance F t j z₀).table m=some packet) :
    m≤age.val := by
  change (z₀.next _ (S.install F t j z₀)).owner=_ at a
  cases k : (S.install F t j z₀) with
  | none => rw [k] at a;contradiction
  | some child =>
    rw [k] at a
    obtain ⟨_,_,_,_,_,rfl,_⟩ := installed_V k a
    rw [installed_table,k] at b
    exact Nat.le_of_lt_succ (after_cut b).1

theorem Arrived.trimmed (h : Arrived J E S t)
    (a : S.start.owner=some (Parent p age letter price)) (b : S.table m=some packet) :
    m≤age.val := by
  cases h with
  | start => contradiction
  | paid => exact trimmed_after a b

namespace Origin

theorem actual (ok : Almanac.permitted L v) (atQ : Attend (F.changed v) q)
    (h : Origin F v q m item) (room : m<p.L.d) : F.newer v q m=some item := by
  obtain ⟨r,z,vr,le,num,post,rfl,_⟩ := h
  have k : AtAge (F.changed v) r q m := by
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact .inl ⟨rfl,by omega⟩
    exact .inr ⟨lt,vr,by rw [elapsed,ite_eq_left atQ];omega⟩
  rw [Almanac.newer_visit ok le k room,post];rfl

theorem younger (atQ : Attend (F.changed v) q)
    (h : Origin F v q m packet) (k₀ : k≤m) (e : F.newer v q k=some item) :
    Origin F v q k item := by
  obtain ⟨r,_,vr,pre,num,_,_,intact⟩ := h
  obtain ⟨i,z,_,_,le,ask,post,rfl⟩ := Almanac.witnessed e
  rcases ask with ⟨rfl,rfl⟩|⟨lt,vi,elapsed'⟩
  · exact Origin.zero _ atQ post
  have ordered : r≤i := by
    apply Nat.le_of_not_gt
    intro bad
    have gap := AtAge.strict bad vr pre
    rw [elapsed'] at gap
    unfold elapsed at gap;rw [ite_eq_left atQ] at gap
    omega
  refine ⟨i,z,vi,le,?_,post,rfl,fun j a => intact j (Nat.lt_of_le_of_lt ordered a)⟩
  have h₁ : block (F.changed v) i≤block (F.changed v) q :=
    Line.label_mono _ le
  rw [elapsed,ite_eq_left atQ] at elapsed'
  omega

end Origin

theorem initial_table (arr : Arrived J E S t) (valid : Almanac.permitted L v)
    (src : Sourced F v S) (full : Filled F v S) (live : Attend (F.changed v) S.first)
    (a : S.start.owner=some (Parent p age letter price)) :
    S.table=Pay.Tape.cut (age.val+1) (F.newer v S.first) := by
  obtain ⟨_,_,_,_,atA,_⟩ := arr.valid_V a
  funext k
  apply option_eq
  intro packet
  constructor
  · intro e
    have le := arr.trimmed a e
    rw [Pay.Tape.cut,ite_eq_left (Nat.lt_succ_of_le le)]
    exact Origin.actual valid live (src e) (Nat.lt_of_le_of_lt le age.isLt)
  intro inner
  obtain ⟨l,g⟩ := after_cut inner
  exact full atA (Nat.le_of_lt_succ l) ((src atA).younger live (Nat.le_of_lt_succ l) g)


end Dossier
end
end GSH.Mixed.Cold

