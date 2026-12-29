module

public import GSH.Realm.Chart

@[expose] public section

/-!
Every high right receiver tests all possible signed short
left arms. This includes the small positive extension, a deep
shift and the short branch of the backup.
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

variable {τ pre reserve : Nat}

variable {P : Area k} {letter : A}
namespace Area

variable {F : Geom.Run A}

theorem quiet (h : tgt.valid) (off : tgt.inc=none)
    (age : F.rightAge (P.chart N reserve letter) b=tgt.age) :
    Geom.SignedQuiet (P.control N reserve letter) F b := by
  intro x z l u
  rw [kind,age,period]
  apply Machine.signedQuiet h off l _ z
  change x≤k.Z
  change x≤2*(P.pre:Int) at u
  have := P.bounded
  have := e.positive
  omega

theorem extra_quiet (h : Machine.Receiver.valid (M:=N) (.extra y))
    (age : F.rightAge (P.chart N reserve letter) b=y) :
    Geom.SignedQuiet (P.control N reserve letter) F b :=
  quiet h rfl (age.trans (Machine.Receiver.other _ _).symm)

theorem long_quiet (h : N.Right w) (tag : N.name w.tag=.inr γ)
    (age : F.rightAge (P.chart N reserve letter) b=w.face.age N.s) :
    Geom.SignedQuiet (P.control N reserve letter) F b := by
  apply quiet (tgt:=.long w) h _ age
  rw [Machine.Receiver.inc,tag];rfl

end Area
end
end GSH.Fixture

