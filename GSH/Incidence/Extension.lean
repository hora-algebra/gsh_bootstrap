module

public import GSH.Incidence.Window
public import GSH.Dispatch.Honesty

@[expose] public section

/-!
Extension of the last product at a high investigation,
without extending the positional observation. This concerns
only literal letters and does not multiply or reorder stamps.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
open Cold
variable {Y : Type} {d i j : Nat} {w : Geom.Tape A M Y d}
    (u : A)

def widthAt : Nat := (S.F.lev K.n).M.toNat

theorem widthAt_le : (S.F.lev K.n).M≤(S.widthAt:Int) := by unfold widthAt;omega

def extend (T : Avoider.Action A M V) {m : Nat} (s : Reading p V H M m) (b : M) : Reading p V H M m :=
  ⟨s.signal,(T.mul s.tail.1 b,s.tail.2)⟩

theorem extension (m₀ : (S.F.lev K.n).M≤m) (lo : m≤r) :
    S.result c f z r=extend T (S.result c f z m) (block T f m r) := by
  have q := (High.spec S.G.Z f z).bounds K.n (Nat.le_refl _)
  have h : (High.track S.G.Z f z K.n).rep≤m :=
    Int.le_trans q.2.1 (Int.le_trans q.2.2 m₀)
  simp only [result,Core.out,evalAt,extend,Scan.last,block]
  rw [cut_add h lo,T.append]

def localRead (s : Word A) (z : Int) : Reading p V H M K.n :=
  S.result c (High.line u s) z S.widthAt

def sample (s : Word A) (z : Int) : Reading p V H M K.n :=
  extend T (S.localRead c u (s.take S.widthAt) z) (T.prod (s.drop S.widthAt))

theorem pieces (lo : (S.widthAt:Int)≤r) :
    (cut f 0 r).take S.widthAt=cut f 0 S.widthAt ∧
    (cut f 0 r).drop S.widthAt=cut f S.widthAt r := by
  have h : (cut f 0 S.widthAt).length=S.widthAt := by simp [cut_len]
  rw [cut_add (Int.natCast_nonneg S.widthAt) lo]
  rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),
    List.drop_append, List.drop_eq_nil_of_le (by omega),h,Nat.sub_self,List.drop_zero,List.nil_append]
  exact ⟨rfl,rfl⟩

theorem sampled (lo : (S.widthAt:Int)≤r) :
    S.sample c u (cut f 0 r) z=S.result c f z r := by
  have h : Mix.Period.Same 0 S.widthAt (High.line u (cut f 0 S.widthAt)) f := by
    apply same_of_cut
    have len : (cut f 0 S.widthAt).length=S.widthAt := by simp [cut_len]
    have e := cut_line u (cut f 0 S.widthAt) (Nat.zero_le S.widthAt) (Nat.le_of_eq len.symm)
    simpa only [Int.natCast_zero,Avoider.part,List.drop_zero,Nat.sub_zero,
      List.take_of_length_le (Nat.le_of_eq len)] using e
  rw [sample, (S.pieces (f:=f) lo).1, (S.pieces (f:=f) lo).2,localRead,result,
    S.G.out_visible _ S.widthAt_le h]
  exact (S.extension c S.widthAt_le lo).symm

end Station
end
end GSH.Dispatch
