module

public import GSH.Stages.Finite

@[expose] public section

/-!
The external alphabet for stage i. Earlier stages are indexed by their
concrete tag numbers and later stages by a reserved bin number. We include
an extra dummy coordinate (the stage itself), fixed to zero at every visit.
-/

set_option autoImplicit false
namespace GSH.Stages
open Mix.External
variable {s : Nat} {δ : Int}

def bins (s : Nat) := 69*s+1
abbrev Bin (s : Nat) := Fin (bins s)

structure Domain (s : Nat) (δ : Int) where
  pos : 0 < δ
  n : Fin s → Nat

def zone (p : 0<δ) (i : Fin s) (h : History i) : Domain s δ where
  pos := p
  n := fun j => if k : j<i then (h j k).count else bins s

namespace Domain
variable (d : Domain s δ)
abbrev Id := Σ i, Fin (d.n i)
def mod (i : Fin s) := Mix.External.base δ (d.n i)
abbrev Point := (i : Fin s) → Fin (d.mod i).toNat

theorem mod_pos (i : Fin s) : 0 < d.mod i := by
  obtain ⟨l,u⟩ := base_range (n:=(d.n i : Int)) (Int.le_of_lt d.pos)
    (Int.le_refl 0) (Int.natCast_nonneg _)
  exact Int.lt_of_le_of_lt l u

def book : Book d.Id (Fin s) where
  max := fun i => d.n i
  nonneg := fun i => Int.natCast_nonneg _
  place := Sigma.fst
  rank := fun x => (x.2.val : Int)+1
  pos := by intro x; omega
  cap := by intro x; have := x.2.isLt; omega
  distinct := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h e
    change i=j at h
    subst j
    have a : x=y := Fin.ext (by dsimp at e; omega)
    exact congrArg (Sigma.mk i) a

def box : Box d.Point (Fin s) where
  coord := fun u i => (u i).val
  inject := fun _ _ h => funext fun i => Fin.ext (Int.ofNat_inj.mp (h i))

theorem inside : d.box.inside (fun i => Mix.External.base δ (d.book.max i)) := by
  intro x i
  change 0≤((x i).val:Int) ∧ ((x i).val:Int)<d.mod i
  have := (x i).isLt
  omega

theorem points : Listed d.Point :=
  listed_pi (Listed.fin _) (fun _ => Listed.fin _)

def pack (u : Fin s → Int) : d.Point := fun i =>
  ⟨(u i % d.mod i).toNat, by
    have := Int.emod_lt_of_pos (u i) (d.mod_pos i)
    have := d.mod_pos i
    omega⟩

theorem coord_pack (u : Fin s → Int) (i : Fin s) :
    d.box.coord (d.pack u) i=u i % d.mod i :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (d.mod_pos i)))

theorem unpack (u v : Fin s → Int)
    (near : ∀ i, GSH.Close (d.mod i) δ (u i) (v i)) :
    d.book.near δ (d.box.coord (d.pack v)) (d.box.coord (d.pack u)) := by
  intro i
  change Mix.Carry.Close (d.mod i) _ _ δ
  simp only [d.coord_pack]
  apply to_carry
  obtain ⟨e,l,h,r⟩ := near i
  exact ⟨e,l,h,by rw [Int.emod_add_emod,Int.emod_emod]; exact r⟩

theorem shifted (u v : Fin s → Int) (e : Fin s → Int)
    (near : ∀ i, GSH.Close (d.mod i) δ (u i + e i) (v i)) :
    d.book.near δ (d.box.coord (d.pack v))
      (fun i => d.box.coord (d.pack u) i+e i) := by
  intro i
  change Mix.Carry.Close (d.mod i) _ _ δ
  simp only [d.coord_pack]
  apply to_carry
  obtain ⟨a,l,h,r⟩ := near i
  refine ⟨a,l,h,?_⟩
  rw [Int.add_assoc,Int.emod_add_emod,Int.emod_emod,←Int.add_assoc]
  exact r

end Domain
end GSH.Stages
