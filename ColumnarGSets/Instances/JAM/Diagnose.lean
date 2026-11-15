module

public import ColumnarGSets.Instances.JAM.Instances
public import ColumnarGSets.Canonical.Computable

@[expose] public section

namespace ColumnarGSets.Instances.JAM

abbrev ChainJAM (n : ℕ) := Core.Chain (Token Unit) 3 n

def plRow (e : Fin 3) : Fin 3 → Token Unit :=
  fun i => if i = e then .zero else .pos ()

def plChain (n : ℕ) (f : Fin n → Fin 3) : ChainJAM n :=
  ⟨fun i => plRow (f i)⟩

def chainToList (n : ℕ) (c : ChainJAM n) : List (Token Unit) :=
  (List.finRange n).flatMap (fun i => (List.finRange 3).map (fun j => c.rows i j))

def allFuns : (n : ℕ) → List (Fin n → Fin 3)
  | 0 => [fun i => i.elim0]
  | n + 1 =>
    (allFuns n).flatMap (fun f =>
      (List.finRange 3).map (fun k =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then f ⟨i.val, h⟩ else k))

def κJAM (n : ℕ) (c : ChainJAM n) : ChainJAM n :=
  Core.κComputable (A := Token Unit) (r := 3) (k := n)
    (P := JAMP) (K := JAMK) allElems c

def numOrbitsPL (n : ℕ) : ℕ :=
  ((allFuns n).map (fun f => chainToList n (κJAM n (plChain n f)))).dedup.length

-- Diagnóstico
#eval (allFuns 2).length  -- esperado: 9
#eval (allFuns 3).length  -- esperado: 27
#eval (allFuns 4).length  -- esperado: 81

#eval numOrbitsPL 2       -- esperado: 2
#eval numOrbitsPL 3       -- esperado: 4
#eval numOrbitsPL 4       -- esperado: 10

end ColumnarGSets.Instances.JAM
