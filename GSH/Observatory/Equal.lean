module

public import GSH.Observatory.Excerpt

@[expose] public section

/-!
The two projections coincide after deleting pads, or when
two compatible low left arms agree with the same right arm.
This includes every slot in the saved interval table.
-/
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

namespace Excerpt
open RecordView
variable (f : Defaults D M V) (b : Nat)


theorem exposed_mod (s : GSH.Sites.Scale) (N : r.System Y c) (q m : Int) :
    exposed s N q (m%N.s.period)=exposed s N q m := by
  unfold exposed
  split
  · funext i
    unfold Intervals.put
    apply Eq.symm
    apply Intervals.periodic _ _ (e:=m/N.s.period)
    dsimp only
    have e := congrArg (fun a => q*a+Intervals.Slot.valAt s i)
      (Int.emod_add_ediv_mul m N.s.period).symm
    exact e.trans (by grind)
  rfl

theorem stable (s : GSH.Sites.Scale) (N : r.System Y c) (q m : Int) (t : Aux) :
    read s N f b q (m%N.s.period) t=read s N f b q m t := by
  rw [read,read,Reading.direct_mod,exposed_mod]

theorem linked (h : Linked N w m i) (fits : Fits k s) (q : Int) :
    exposed s N q m=exposed s N q i := by
  unfold exposed
  split
  · exact h.tables _ fits
  rfl

theorem replay (h : Linked N w m i) (fits : Fits k s) (q : Int) (t : Aux) :
    read s N f b q m t=read s N f b q i t := by
  rw [read,read,h.raw,linked h fits]

end Excerpt
end
end GSH.Fixture

