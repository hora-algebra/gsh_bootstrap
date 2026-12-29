module

public import GSH.Mixed.Geom.PanelExpose

@[expose] public section

/-! An age read suffices for the exact mate test at every
relevant distance. A large nominal representative cannot be
confused with a small physical span. -/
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


open Geom Geom.Tape Cold Machine
variable {g : RawScale} {R : Raw A g} {W : Geom.Control R} {pin : Pins W}
    {word word' : Word A} {j₀ i₀ a₀ c₀ n₀ h₀ b₀ : Nat} {C₀ : Code A M}
    {o : Run A → Prior → Incidence.Record D M V b Aux}
    {t : Incidence.Program A M V D b Aux g.d}
    {A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux)}
    {Z : Panel W word T t} {Q B : Group A}


open Incidence
variable {lens : Lens} {brief : Option Int} {h : Nat}

theorem mate_span (pic : lens.picture a₀ brief x)
    (pos : (0:Int)<i₀) (small : (i₀:Int)≤g.d)
    (room : lens.cap g.d≤b) (lo : 3*(g.d:Int)≤lens.Y) :
    near (some (lens.display b i₀ brief x)) (3*g.d) h ↔ h=a₀*i₀ ∧ h≤3*g.d := by
  have lim := pic.margin pos small room
  have big := Nat.le_mul_of_pos_right a₀ (show 0<i₀ by omega)
  rw [←Int.natCast_mul] at lim
  constructor
  · rintro ⟨_,eq,_,size,eq'⟩
    have same := Option.some.inj eq
    subst_vars
    simp only [span] at lim
    omega
  rintro ⟨eq,hi⟩
  obtain ⟨ex,code⟩ := pic.actual pos small room (by omega)
  rw [←Int.natCast_mul] at code
  exact ⟨_,rfl,ex,by omega,by omega⟩

namespace PanelRead
variable (fit : Almanac.Sufficient lens A₀) (same : Z.run=B.run)
include fit same

theorem west (read : Almanac.ExposedU lens Z.ref c₀ B.y B.run.q x brief) :
    Z.ExactWest B.y := by
  intro i
  rw [←Z.ref_saved,read.stored,same]
  exact mate_span read.known read.positive read.short fit.wide (by have := fit.large;omega)

theorem east (read : Almanac.ExposedV lens Z.ref c₀ B.x B.run.q x brief) :
    Z.ExactEast B.x := by
  intro i
  rw [←Z.ref_saved,read.stored,same]
  exact mate_span read.known read.positive read.short fit.wide (by have := fit.large;omega)

end PanelRead
end
end GSH.Fixture

