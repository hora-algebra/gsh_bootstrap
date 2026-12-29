module

public import GSH.Endorse.Permission

@[expose] public section

set_option autoImplicit false
namespace GSH.Endorse
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Incidence Beacon
open scoped Classical
noncomputable section

variable {A M V Aux E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j k a r q m h n b origin costs anchor : Nat}
    {U : Tables p} {D : Ports U n}
    {t u : Incidence.Program A M V D b Aux g.d}
    {l z w y e v l' z' e' w' : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {S : Bidding.Screen t L} {miss : Nat → Prop} {δ x x' : Int}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
open Bidding
open Mix.Residues
open Journal Hot
open GSH.Mixed.Cold.PortPack
variable {J₀ : Dispatching F} {E₀ : Ledger F}
    {log log' : Journal A M (Record D M V b Aux) g.d} {σ τ : RegisterState A M V D b Aux g.d}
    {hist : Replacement p} {l₀ : Nat} {χ : Color p}

open Dispatch Settling
variable {H : Type} {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S₀ : Dispatch.Station K P} {G₀ : Board K H (Record D M V b Aux) g.d}
    {i₀ x₀ n₀ : Nat} {before₀ : In p V} {later₀ : Out p M V}
    {post : Option Nat} {msg : HName p} {value : F.Prompt S₀ G₀}
    {tag : S₀.tag} {req : Instructions D M V}
    {pt : WellFormed L t} {size : PortPack.Sized E₀ (l₀+3)}

def survey (E₀ : Ledger F) (t : Incidence.Program A M V D b Aux g.d)
    (l k : Nat) (δ : Int) (v : Future p) : Prop :=
  let m := PortPack.budget p (l+3) E₀.radius
  (∃ z, PortPack.low F t m k z ∧ ColumnsAt U δ z.column v) ∨
  (∃ j, raw F t m k j ∧ ColumnsAt U δ (E₀.voice.column t j) v)

variable {v₀ : Future p}

theorem survey.sent (yes : survey E₀ t l₀ k δ v₀) (hist : Replacement p) (r : Nat) :
    (listAt E₀ l₀ t k hist r).New U δ v₀ := by
  rcases yes with ⟨z,h,e⟩|⟨j,h,e⟩
  · refine ⟨_,.inl ⟨z,h,rfl⟩,?_⟩
    simpa only [Int.add_zero] using mapped e 0
  refine ⟨_,.inr ⟨j,h,rfl⟩,?_⟩
  simpa only [Int.add_zero] using mapped e 0

theorem directed (voice : E₀.voice=F.voices U value)
    (ok : Authorized F S₀ G₀ u i x₀ q before₀ (S₀.east tag) post msg)
    (tagged : S₀.read tag=req.call)
    (chosen : req.Ready (queried (anchors size pt k hist r) F t miss k anchor h) k anchor)
    (origin : EqAt U δ anchor (F.anchor S₀ G₀ u i))
    (yes : survey E₀ t l₀ k δ v₀) :
    Beacon.Signed U (E₀.voice.row u i) v₀ := by
  have coord : EqAt U δ anchor ((F.anchor S₀ G₀ u i:Int)%U.total) :=
    Eq.trans origin (congr_sub (Int.emod_emod _ _).symm rfl)
  have first : RowsAt U δ (Beacon.Past.atEnd (.high req.call.1.data.Z req.call.1.data.z) anchor)
      (E₀.voice.row u i) := by
    rw [voice]
    change RowsAt _ _ _ (F.highRowAt S₀ G₀ U u i)
    rw [Almanac.highRowAt,ok.desk]
    change RowsAt _ _ _
      (Beacon.Past.atEnd (.high (S₀.read tag).1.data.Z (S₀.read tag).1.data.z) _)
    rw [tagged]
    exact coord.row _
  obtain ⟨_,seen,e⟩ := yes.sent hist r
  exact (same_signed first e).mp (chosen.right _ seen)

end
end GSH.Endorse
