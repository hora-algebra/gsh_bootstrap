module

public import GSH.PortLamps.Move

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {hist : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture GSH.Fixture.EqualEnd Mix.Microscopic
variable {d₀ d₁ : Int} {i' c₀ c₁ : Nat} {lam : D.E.Mark}

namespace LitU

theorem read_again (old : A₁.right U d₀)
    (eq : EqAt U 0 d₀ d₁) : A₁.right U d₁ := by
  constructor
  · intro j z
    exact (same_signed (eq.row _) (show ColumnsAt U 0 j j from rfl)).mp (old.1 _ z)
  · intro a z x u
    have stable : EAt U 0 a a := by
      cases a
      · exact .single (EqAt.zero.mpr rfl)
      exact .left (EqAt.zero.mpr rfl) _
    exact (ItemAt.tests (.first (EqAt.zero.mpr rfl) eq u) stable).mp (old.2 _ z x u)

theorem compress (old : LitU F (B:=B) Z A₁ δ cut t)
    (wide : Almanac.Lit W F B Z)
    (small : B.Q≤s.g)
    (seen : a.Known L t)
    (ex : Almanac.ExposedU W a cut y₀ q₀ r₀ brief)
    (period : q₀=(a.data.val.q.val:Int)) (ref : F.Represents a cut k) :
    LitU F (B:=B) Z A₁ δ k t := by
  obtain ⟨qmul,mul⟩ := ex.move wide ref
  obtain ⟨m,ray,nx,clear,tag,keep⟩ := old.lit
  have high : (cut:Int)≤k := by rcases ref.2.2 with h|h <;>omega
  have congr (n : Int) (h : n∣W.T) : ((k:Int)-δ)%n=(cut-δ)%n := by
    apply Mix.Residues.congr_sub _ rfl
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (Int.dvd_trans h mul))
  refine ⟨read_again old.read (EqAt.zero.mpr (congr _ wide.signs).symm),?_⟩
  have seenAt : ∀ x, A₁.later x → ray.1.sees (x-(k-δ)) := by
    intro x e
    unfold Beacon.View.sees
    rw [Mix.Residues.congr_sub (x:=x) rfl (congr _ wide.right_order)]
    exact keep x e
  rcases ref.2.2 with same|⟨_,_,gap⟩
  · rw [←same] at seenAt ⊢
    exact old.lit
  have q := ex.positive
  have x := ex.short
  have w := wide.window
  have per := Almanac.local_period seen ex.margin period q R.letter
  have tags {w' : Int} (e : w'=m ∨ w'-k=m-cut) := Compass.same_tag B (Int.dvd_trans wide.micro_order mul)
    (Int.dvd_trans wide.rough mul) high e tag
  rcases Compass.change_origin B high (by omega : (k:Int)+q₀+B.k≤a.output)
      per q qmul nx with ⟨_,same⟩|⟨m',same,dif,key⟩
  · exact ⟨m,ray,same,clear.inside (by omega) (Nat.le_refl _),tags (.inl rfl),seenAt⟩
  have := B.look
  have := B.bp
  have := F.space.facts
  have := F.space.room
  exact ⟨m',ray,same,fun _ _ _ => by omega,tags (.inr dif),seenAt⟩
end LitU

end PortFront
end
end GSH.Mixed.Cold

