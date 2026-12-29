module

public import GSH.Realm.Ground

@[expose] public section

/-!
A single bundle builds the natural raw chart and its
controller from the same arithmetic table. The setting has
no knowledge of the eventual symbols passing through it.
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

variable (P : Area k) (N : r.System Y c) (reserve : Nat)

def basis : Counter.Setup N.s (ground N reserve) where
  toFits := ground_fits N reserve
  pre := P.pre
  Q₀ := L.Q.toNat
  τ₀ := P.τ
  wide := P.ample
  early := P.early
  small := by
    change 0<L.Q.toNat ∧ L.Q.toNat≤e.early.d.toNat
    have := e.before
    have := L.pos;have := L.stride;have := L.gap;have := L.radius;have := L.look
    omega
  first := by
    change P.pre+P.τ+e.early.d.toNat≤N.s.C.toNat
    have a : k.Z≤N.s.C := N.nearC
    have := P.bounded;have := P.small;have := P.ample;have := e.positive
    omega
  late := foundation_nat N

variable (letter : A)

def chart := (P.basis N reserve).toFits.raw letter L.raw N.table

def control : Geom.Control (P.chart N reserve letter) :=
  (P.basis N reserve).control letter L.raw N.table

theorem covariant : Geom.OffsetCovariant (P.chart N reserve letter) :=
  fun _ p z => L.covariant p z

theorem period : ((ground N reserve).period:Int)=N.s.period :=
  (ground_fits N reserve).period

theorem turn (i : Nat) :
    (P.chart N reserve letter).top i=(N.s.theta i).toNat := (Eq.refl _).symm

theorem align (q : Nat) (f : High.Line A) :
    (P.chart N reserve letter).phase q f=L.raw q f := (Eq.refl _).symm


theorem stage (i : Nat) :
    (P.control N reserve letter).stage i=(N.s.stage i).toNat := (Eq.refl _).symm

theorem kind (i : Nat) :
    (P.control N reserve letter).kind i=N.table.kind i := (Eq.refl _).symm

theorem trim (i : Nat) :
    (P.control N reserve letter).trim i=N.table.trim i := (Eq.refl _).symm

theorem shortened (i : Nat) :
    (P.control N reserve letter).trim i≤3*(ground N reserve).d :=
  Reading.index_bound N i

theorem enough : 4*(P.pre:Int)+e.early.reach≤k.Z := by
  have := e.spine;have := P.bounded;have := S.F.toFrame.positive;omega

end Area
end
end GSH.Fixture

