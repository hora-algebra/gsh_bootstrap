module

public import GSH.Mixed.VOldInk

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

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}


theorem fresh_lowV
    (opens : c.kind.right) (q : Nat) :
    vMark c.norm.row q=⟨c.saved.right.packet.forecast,c.cache.1.shift (q:Int)⟩ := by
  rw [←c.cache_norm]
  unfold PortRef.row Record.row
  dsimp only
  rw [ite_eq_left (show c.norm.kind.right=true from opens)]
  rfl

theorem identify_new (typed : Archive.Typed E) (ok : Almanac.permitted L w)
    (alive : Alive (F.changed w) q) (old : j≤q)
    (frozen : ∀ k, j<k → ¬Paid w k) (ticket : J.all w i j=some o) :
    Identified F w (key+1) j q (vMark (E.announce w i).row q) o.plan := by
  rw [Dispatching.all] at ticket
  split at ticket
  · next hi =>
    rw [E.high_at ok hi.2]
    have sign : (vMark (E.voice.row (erase w) i) q).isH := by
      have code := typed (erase w) i
      unfold Row.isH
      change (match (E.voice.row (erase w) i).kind with
        | .lowV .. => false | _ => true)=true
      cases hv : (E.voice.row (erase w) i).kind <;> simp [hv,slotRole] at code ⊢
    obtain ⟨_,_,_,_,h⟩ := Almanac.h_valid.mp ticket
    rw [highResult] at h
    split at h
    · cases h;exact sign
    contradiction
  obtain ⟨a,c,owns,rfl⟩ := Dispatching.low_valid ticket
  rw [J.low_own owns] at ticket
  rw [(E.low_at ok owns).1]
  split at ticket
  · contradiction
  next soft =>
    split at ticket
    · next opens =>
      have eq := ((Almanac.v_spec owns).mp (Almanac.v_valid ticket)).2
      let P := F.line (erase w)
      have y : c.output≤q := Nat.le_trans (Nat.le_trans (le_portPost _ _) (Nat.le_of_eq eq)) old
      have live : P.pick c.output<P.bound := Nat.lt_of_le_of_lt
        ((search P.site P.bound c.output).least q y alive.1 alive.2) alive.1
      rw [portPost,ite_eq_left live] at eq
      have written := Almanac.post_exact (F:=F) ok owns.end_known
        ⟨opens,Bool.eq_false_iff.mpr soft⟩ live
      rw [eq] at written
      rw [Almanac.askV,billV] at ticket
      split at ticket
      · cases ticket
        exact ⟨j,_,_,written,frozen,rfl,by intro e;contradiction,rfl,.inl ⟨rfl,rfl⟩,fresh_lowV opens q⟩
      contradiction
    next single =>
      have sign : (vMark c.norm.row q).isH := by
        unfold PortRef.row Record.row
        dsimp only
        rw [ite_eq_right (show ¬c.norm.kind.right=true from single)]
        rfl
      rw [Almanac.askU] at ticket
      split at ticket
      · obtain ⟨_,_,m⟩ := Option.bind_eq_some_iff.mp ticket
        obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp m
        split at e
        · cases e;exact sign
        contradiction
      contradiction

end Dossier
end
end GSH.Mixed.Cold

