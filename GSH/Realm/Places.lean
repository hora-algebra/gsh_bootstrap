module

public import GSH.Realm.Quiet
public import GSH.Ages.Raw

@[expose] public section

/-!
Low agreements use ordinary copies as physical ages. The
arithmetic placement always yields the prescribed raw split.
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


theorem split {i : Nat} (cnt : N.Contact i z (.long l) (.long w))
    (lu : N.low l.tag) (rv : N.low w.tag) (pad : 0≤z) (reserve : Nat) :
    Raw.Split (ground N reserve) i (l.face.age N.s).toNat
      (w.face.age N.s).toNat z.toNat := by
  obtain ⟨_,_,a⟩ := lu
  obtain ⟨_,_,d⟩ := rv
  exact (ground_fits N reserve).split (Machine.Left.direct cnt.send _ _ a)
    (Machine.Right.direct cnt.receive _ _ d) pad i cnt.equation.symm

theorem place (support : (P.chart N reserve letter).Support word B₀.lo B₀.hi pitch h)
    (h₀ : Reading.Delivered N ((P.chart N reserve letter).count h pitch B₀.lo B₀.hi)
      α ω post offset title l w) :
    (P.chart N reserve letter).Low word B₀ pitch h
      (l.face.age N.s).toNat (w.face.age N.s).toNat
      (N.s.pads ((P.chart N reserve letter).count h pitch B₀.lo B₀.hi)).toNat := by
  have g := h₀.contact
  have f := N.low_width ((P.chart N reserve letter).count h pitch B₀.lo B₀.hi)
  have u : N.low w.tag := ⟨_,_,h₀.other⟩
  refine ⟨support,?_,split g ⟨_,_,h₀.primary⟩ u f reserve⟩
  have := h₀.toPair.long g.equation u f
  rw [turn]
  omega

end Area
end
end GSH.Fixture

