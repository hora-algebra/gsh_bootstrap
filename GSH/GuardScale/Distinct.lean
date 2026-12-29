module

public import GSH.GuardScale.Transfer

@[expose] public section

/-!
The guard may have some signed summands. Within a fixed key
the allowed left vectors (and likewise right vectors) are
still unique when their encodings agree modulo the block size.
The proof supplies an arbitrary common opposite arm.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook
variable {F Q x y z a b n d t v m k α β : Int}
open Pack
variable {A P R : Type} {w : Schema A P R} {j : Stages.Part}
    {N : Int}

namespace Window
variable (W : Window w j N) {l r : Cell j A P R}


variable {l' r' : Cell j A P R} {m : Key A P R j.T}

theorem opposite (w : Schema A P R) (j : Stages.Part) (m : Key A P R j.T) :
    ∃ l r, m.Left w.toScale l ∧ m.Right w.toScale r := by
  obtain ⟨l,r,u,v,_⟩ := fill (m.gate w.toScale) (fun _ => 0) (fun _ => w.zero)
  exact ⟨l,r,u,v⟩

theorem common (w : Schema A P R) {j : Stages.Part}
    {l l' r r' : Cell j A P R} {m : Key A P R j.T}
    (a : m.Left w.toScale l) (b : m.Left w.toScale l')
    (u : m.Right w.toScale r) (v : m.Right w.toScale r')
    (z : ((w.block j).enc l+(w.block j).enc r)%(w.block j).size=
      ((w.block j).enc l'+(w.block j).enc r')%(w.block j).size) :
    valSum l r=valSum l' r' := by
  rw [←LowPulse.Block.add,←LowPulse.Block.add] at z
  exact ((w.block j).exact (united a u) z).symm.trans ((w.block j).read (united b v))

theorem same_left (u : m.Left w.toScale l) (v : m.Left w.toScale l')
    (same : (w.block j).enc l%(w.block j).size=(w.block j).enc l'%(w.block j).size) :
    l=l' := by
  obtain ⟨_,r,_,b⟩ := opposite w j m
  have h := common w u v b b (by rw [Int.add_emod,same,←Int.add_emod])
  funext i
  have t : l i+r i=l' i+r i := congrFun h i
  omega

theorem same_right (u : m.Right w.toScale r) (v : m.Right w.toScale r')
    (same : (w.block j).enc r%(w.block j).size=(w.block j).enc r'%(w.block j).size) :
    r=r' := by
  obtain ⟨l,_,b,_⟩ := opposite w j m
  have h := common w b b u v (by rw [Int.add_emod,same,←Int.add_emod])
  funext i
  exact Int.add_left_cancel (congrFun h i)

theorem native (u : m.Left w.toScale l) (v : m.Left w.toScale l')
    {s : Summary w.toScale A P R} (k : Pins s l) (e : Pins s l')
    {a : A} (yes : m.native a) :
    (∀ o, l (.inl o)=l' (.inl o)) ∧
      ∀ f, panel l a f=panel l' a f := by
  refine ⟨fun o => (k o).trans (e o).symm,?_⟩
  intro f
  cases t : m.index with
  | none => rw [Key.left_free u yes t,Key.left_free v yes t]
  | some j => rw [Key.left_owner u yes t,Key.left_owner v yes t]

end Window
end
end GSH.GuardScale

