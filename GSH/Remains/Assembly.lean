module

public import GSH.Remains.Slots

@[expose] public section

/-!
The real clock observation supplies all required arithmetic
inputs to copy agreement, including the eventual modulus
for every preassigned internal observer.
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

variable {p₁ p₂ : Geom.Plan} {m₁ m₂ : Nat}
namespace RecordView.Linked

theorem order (N : r.System Y c) (reserve : Nat) :
    r.W.toNat∣(ground N reserve).period := by
  apply Int.natCast_dvd_natCast.mp
  rw [Area.period,Int.toNat_of_nonneg (Int.le_of_lt r.positive)]
  exact N.s.controls

theorem late (N : r.System Y c) (m : Nat) (large : 200≤N.s.theta m) :
    r.W.toNat≤m := by
  have f : r.W≤N.s.C := N.s.wc
  have a := Int.le_of_dvd N.s.basePos (Int.dvd_trans N.s.bottom
    (Int.dvd_trans N.s.center N.s.units))
  have b := Int.mul_le_mul_of_nonneg_right large (Int.le_of_lt N.s.basePos)
  have := (N.s.bounds m).1
  have := N.s.basePos
  omega

theorem space (P : Area k) (N : r.System Y c) (reserve : Nat) (letter : A) :
    20*(ground N reserve).d+(P.control N reserve letter).τ₀+1≤r.W.toNat := by
  have a := P.small
  have b := e.positive
  have c : k.Z<r.W := r.tune.large.1
  have := k.range
  change 20*e.early.d.toNat+P.τ+1≤r.W.toNat
  omega


theorem controls (h : Linked N w p₁.n p₂.n)
    (a : p₁.Good (P.control N reserve letter)) (b : p₂.Good (P.control N reserve letter))
    (wide : 200≤N.s.theta p₁.n) (wide' : 200≤N.s.theta p₂.n)
    (left : p₁.i=p₂.i) (pitch : p₁.q=p₂.q) (end₁ : p₁.n-p₁.w=p₂.n-p₂.w)
    (end₂ : p₁.n-p₁.b=p₂.n-p₂.b) (near : p₁.near=p₂.near) :
    Controls (P.control N reserve letter) r.W.toNat p₁ p₂ :=
  ⟨a,b,left,pitch,end₁,end₂,near,h.flags.1,h.flags.2,h.tops _ _ _,
    space ..,late N _ wide,late N _ wide',h.narrow _⟩

theorem copies (h : Linked N w p₁.n p₂.n)
    (p : Controls (P.control N reserve letter) r.W.toNat p₁ p₂) :
    p₁.copies (P.control N reserve letter)%r.W.toNat=
      p₂.copies (P.control N reserve letter)%r.W.toNat :=
  p.modulus (order ..) h.modW

end RecordView.Linked
end
end GSH.Fixture

