module

public import GSH.Realm.Places
public import GSH.Mixed.Geom.TrialLow

@[expose] public section

/-!
Both exposed integers in a physical low agreement have
sufficient length for a geometric division at the real trial.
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

variable {B₀ : Barrier} {h : High.Line A} {word : Word A} {pitch : Nat}
    {ω : Incidence.Closing D M V} {post : k.post} {offset : k.offsets} {title : Y}


theorem margins (del : Reading.Delivered N m α ω post offset title l w) (reserve : Nat) :
    98*(ground N reserve).base≤(l.face.age N.s).toNat ∧
    98*(ground N reserve).base≤(w.face.age N.s).toNat := by
  have a := (ground_fits N reserve).base
  have := del.leads
  omega

theorem division
    (offer : ((P.chart N reserve letter).layout word).Offers (.low B₀))
    (support : (P.chart N reserve letter).Support word B₀.lo B₀.hi pitch h)
    (del : Reading.Delivered N ((P.chart N reserve letter).count h pitch B₀.lo B₀.hi)
      α ω post offset title l w) :
    Trial.Division (P.control N reserve letter)
      (Trial.low offer (place support del))
      (Trial.aligned B₀ pitch h (l.face.age N.s).toNat (w.face.age N.s).toNat
        (N.s.pads ((P.chart N reserve letter).count h pitch B₀.lo B₀.hi)).toNat) :=
  Trial.low_division _ offer _ (margins del reserve).1 (margins del reserve).2

end Area
end
end GSH.Fixture

