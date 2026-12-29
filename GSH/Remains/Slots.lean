module

public import GSH.Remains.Deleted
public import GSH.Observatory.RecoveredTick

@[expose] public section

/-! The top and remainder hypotheses of the comparison lemma
follow from the two compatible low holdings. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}

variable {p₁ p₂ : Geom.Plan} {m₁ m₂ : Nat}
namespace RecordView.Linked

variable (h : Linked N w m₁ m₂)
include h

theorem flags :
    N.table.kind m₁=N.table.kind m₂ ∧ N.table.trim m₁=N.table.trim m₂ := by
  obtain ⟨l,z,a,f⟩ := h.first
  obtain ⟨l',z',b,g⟩ := h.last
  have t := a.agrees f b g
  exact ⟨t.2.1,t.2.2.1⟩

theorem tops (P : Area k) (reserve : Nat) (letter : A) :
    attemptStage (P.control N reserve letter) m₁ ↔
    attemptStage (P.control N reserve letter) m₂ := by
  obtain ⟨l,z,a,f⟩ := h.first
  obtain ⟨l',z',b,g⟩ := h.last
  have c := (a.views f h.low b g).stage
  obtain ⟨_,v,_,_,j⟩ := Counter.bounded_top _ _ _ c
  have := N.s.cyclic m₁
  have := N.s.cyclic m₂
  have := (ground_fits N reserve).turns
  rw [attemptStage,attemptStage,Area.stage,Area.stage]
  omega

theorem narrow (reserve : Nat) (u : Nat) (small : u<r.W.toNat) :
    m₁%(ground N reserve).period=u ↔ m₂%(ground N reserve).period=u := by
  obtain ⟨l,z,a,f⟩ := h.first
  obtain ⟨l',z',b,g⟩ := h.last
  have d := a.tiny f h.low b g (Int.natCast_nonneg u) (show (u:Int)<r.plan.W by
    change (u:Int)<r.W;omega)
  rw [←Int.ofNat_inj,←Int.ofNat_inj,Int.natCast_emod,Int.natCast_emod,
    Area.period]
  exact d


theorem modW : m₁%r.W.toNat=m₂%r.W.toNat := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,Int.toNat_of_nonneg (Int.le_of_lt r.positive)]
  exact congrArg Reading.residue h.raw

end RecordView.Linked
end
end GSH.Fixture

