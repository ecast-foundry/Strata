# Columnar G-Sets — Formalización en Lean 4

Formalización en Lean 4 + Mathlib del artículo **`CG-Sets.tex`**
(*Orbits of Columnar G-Sets: Canonical Forms, Burnside Enumeration, and the JAM Case Study*, Castillo).

El artículo está en la raíz del repositorio; los archivos `.lean` lo reproducen teorema por teorema.

---

## 0. Resumen ejecutivo

Este repositorio formaliza **la teoría de columnar G-sets** (§3–§5 de `CG-Sets.tex`) y su **instanciación a JAM** (§5–§7). La dirección de dependencia es:

```
Columnar G-sets  -->  JAM  -->  canonJAM
   (teoría)         (instancia)  (implementación)
```

y **no** al revés. Los columnar G-sets son el objeto matemático primario; JAM es una instancia concreta con `Σ := Token Unit`, `K := Z/2`, `P := S₃`, `r := 3`.

El Lean actual tiene la flecha invertida: `Chain` depende de `OptionType`, `JamEquiv` depende de `S₃ × Z/2`, `cols` depende de `Fin 3`. Corregir esa inversión es la primera tarea (§5).

Adicionalmente, el repositorio deja preparado el terreno para una **teoría general de alfabetos canónicos** (línea futura, no construida aquí). Cuando llegue, se conectará como:

```
Columnar G-sets  -->  Alfabetos  -->  JAM
   (capas 1-4)        (capa 6)       (capa 5)
```

sin necesidad de refactorizar nada existente.

---

## 1. Artefactos

Hay tres artefactos que se confunden fácilmente. Conviene mantenerlos separados:

| # | Artefacto | Estado | Rol |
|---|---|---|---|
| 1 | `Orbits_as_multisets.tex` | Formalizado (con un `sorry` documentado: `jamEquiv_iff_cols`) | Paper JAM-específico. Primera formalización. |
| 2 | `CG-Sets.tex` | **En curso** | Paper de Columnar G-sets. Teoría general que el paper JAM usaba implícitamente. **Este repo lo refleja**. |
| 3 | Teoría de alfabetos canónicos | No iniciado | Línea futura. No está en este repo ni entra en su plan. |

**Compromiso**: no se construye (3) aquí. Solo se deja el terreno preparado para que se conecte sin refactorizar.

---

## 2. Dirección de dependencia

Regla que gobierna todo el diseño y que **el Lean actual viola**:

```
Columnar G-sets (objeto primario)
    |
    +--> JAM (instancia)
    |
    +--> Alfabetos (refinamiento futuro)
             |
             +--> JAM
```

Es decir:

- `Chain`, `OrbitEquiv`, `cols`, `κ` — teoría general. Variables libres `Σ`, `K`, `P`, `r`, `k`.
- `Token`, `OptionType`, `ValidRowPL`, `XPL`, `S_PL`, `jamEquiv_iff_cols` — instancia JAM. Solo en `Instances/JAM/`.
- `IsCanonicalAlphabet`, clasificación de alfabetos — capa futura. Solo en `Theory/Alphabets/` cuando llegue.

El Lean actual invierte la flecha: `Chain` depende de `OptionType`, `JamEquiv` depende de `S₃ × Z/2`, `cols` depende de `Fin 3`. Corregirlo es la primera tarea (§5).

---

## 3. Regla de diseño

> **Todo lo que sea teoría general de G-conjuntos vive con `Σ`, `K`, `P`, `r`, `k` como variables libres. Todo lo que sea JAM vive con `Σ := Token Unit`, `K := Z/2`, `P := S₃`, `r := 3` fijos, y solo en `Instances/JAM/`.**

Esto no es "generalizar el artículo" ni "adelantar el segundo paper". Es **poner cada cosa en su capa**. El artículo ya lo hace en el texto (§3 abstracto, §5 JAM); el Lean debe reflejarlo.

---

## 4. Requisito transversal: computabilidad

**Ningún `noncomputable` que no sea estrictamente necesario.** En particular:

- El orden total `s` sobre `Chain Σ r k` **debe ser computable**, definido explícitamente como comparación lexicográfica, **no** vía `LinearOrder.lift' Fintype.equivFin` (que es `noncomputable` por el uso interno de `Classical.choice`).
- `κ`, `S_PL`, `card_orbits_formula` y las formas cerradas del Teorema 5.7 deben poder evaluarse con `native_decide` para `k ≤ 8`.

**Esto no es negociable**: es lo que permite verificar numéricamente los resultados del paper contra los conteos publicados. Un `noncomputable` aquí es un cuello de botella que bloquea la validación empírica y deja el Teorema 5.7 como un `sorry` disfrazado.

**Detalle técnico crítico**: `Pi.instLinearOrder` de Mathlib4 **también es `noncomputable`** (usa `Classical.decEq` internamente). No sirve. Hay que definir el orden lexicográfico a mano (§5.4). Y `Finset.min'` también es `noncomputable` en Mathlib4, así que la versión computable de `κ` debe usar `foldr` sobre una lista de la órbita (§5.4).

---

## 5. Correcciones propuestas

Seis correcciones. Cinco son independientes de la teoría de alfabetos y **deben hacerse de todos modos** (el paper las pide). La sexta deja la puerta abierta.

### 5.1. Eliminar `Test.lean` y `todos.lean`

`Test.lean` contiene un `sorry` trivial que ensucia el log. `todos.lean` es un volcado de dependencias que no pertenece al repo. Eliminar ambos. Costo: 2 minutos.

### 5.2. Bug en `Burnside.lean`

**Ya corregido** en la rama actual: `card_orbits_formula` usa `X` genérico, no `XPL n`. Sin acción.

### 5.3. `jamEquiv_iff_cols` descompuesto

Único `sorry` esencial del paper. Probar directamente con `Multiset` es friccional; conviene descomponerlo en tres lemas:

```lean
-- Paso 1: multiconjunto igual => existe permutación.
-- Único paso con fricción de Multiset. Para r = 3, la alternativa
-- robusta es fin_cases + decidir la permutación explícitamente.
lemma cols_eq_iff_exists_perm {a b : Chain Σ r k} (hr : r = 3) :
    Chain.cols a = Chain.cols b ↔
    ∃ π : Equiv.Perm (Fin r), (π, 1) • a = b := by
  sorry

-- Paso 2: la órbita de G se descompone en las S_r-órbitas de a y v • a.
-- Ya está probado como jamEquiv_iff_orbit_union, solo hay que generalizar
-- a K finito usando Finset.univ.sum sobre K.

-- Paso 3: composición pura.
theorem jamEquiv_iff_cols (a b : Chain (Token Unit) 3 k) :
    JamEquiv a b ↔
    Chain.cols a = Chain.cols b ∨ Chain.cols a = Chain.cols (v • b) := by
  rw [orbit_union, cols_eq_iff_exists_perm (rfl),
      cols_eq_iff_exists_perm (rfl)]
  tauto
```

Costo: 2–3 días.

### 5.4. `κ` computable — definición explícita

Hay **dos trampas** de Mathlib4 que hay que evitar:

1. **`Pi.instLinearOrder` es `noncomputable`** (usa `Classical.decEq` internamente). No sirve.
2. **`Finset.min'` es `noncomputable`** (usa `Classical.choose` sobre `Nonempty`). No sirve ni siquiera con `LinearOrder` computable.

La solución es definir el orden lexicográfico **a mano** y computar el mínimo con `foldr` sobre una lista:

```lean
-- En Core/Chain.lean
def chainLexLe [LinearOrder Σ] (a b : Chain Σ r k) : Bool :=
  go a.rows b.rows
where
  go : (Fin k → Fin r → Σ) → (Fin k → Fin r → Σ) → Bool := ...

-- Lema auxiliar requerido para le_antisymm.
lemma chainLexLe_antisymm [LinearOrder Σ] [DecidableEq Σ]
    {a b : Chain Σ r k} (hab : chainLexLe a b = true)
    (hba : chainLexLe b a = true) : a = b := ...

instance [LinearOrder Σ] [DecidableEq Σ] :
    LinearOrder (Chain Σ r k) where
  le := fun a b => chainLexLe a b = true
  -- le_refl, le_trans, le_antisymm, le_total: ~30 líneas
```

El orden sobre `Σ` (que para JAM es `Token Unit`) también se define explícitamente caso por caso:

```lean
-- En Instances/JAM/Tokens.lean
def tokenLexLe : Token Atom → Token Atom → Bool
  | .zero, _ => true
  | .fixed _, _ => true
  | .pair _ _, _ => true
  | .pos a, .pos b => a ≤ b
  | .neg a, .neg b => a ≤ b
  | _, _ => false
```

La versión computable de `κ` usa `foldr`, **no** `Finset.min'`:

```lean
-- En Canonical/Computable.lean
def kappaComputable [LinearOrder Σ] [DecidableEq Σ] [Fintype (P × K)]
    (a : Chain Σ r k) : Chain Σ r k :=
  (Finset.univ : Finset (P × K)).toList.foldr
    (fun g acc => if g • a ≤ acc then g • a else acc) a

-- Coincide con κ.
theorem kappaComputable_eq_kappa [LinearOrder Σ] [DecidableEq Σ]
    [Fintype (P × K)] (a : Chain Σ r k) :
    kappaComputable a = kappa a := ...
```

Con esto, `κ` es computable y `native_decide` funciona para `S_PL n` con `n ≤ 8`.

Costo: 4–5 días (es el refactor más técnico).

### 5.5. Los tres hooks: `Chain`, `OrbitEquiv`, `cols` con variables libres

No es trabajo nuevo; es poner cada cosa en su capa.

#### 5.5.1. `Chain` sin `OptionType` — como `structure`, no `abbrev`

```lean
-- En Core/Chain.lean
structure Chain (Σ : Type) (r k : ℕ) : Type where
  rows : Fin k → Fin r → Σ
  deriving Fintype

abbrev Row (Σ : Type) (r : ℕ) : Type := Fin r → Σ

abbrev Column (Σ : Type) (k : ℕ) : Type := Fin k → Σ

@[ext] lemma Chain.ext {c₁ c₂ : Chain Σ r k}
    (h : c₁.rows = c₂.rows) : c₁ = c₂ := ...

instance : CoeFun (Chain Σ r k) (fun _ => Fin k → Fin r → Σ) :=
  ⟨Chain.rows⟩
```

**¿Por qué `structure` y no `abbrev`?** Porque `structure` genera `Chain.ext`, `Chain.mk`, `.rows` y la `CoeFun` — todas dependencias reales del código actual (`Chain.ext` aparece en `Valid.lean`, `GroupAction.lean`, `Canonical.lean`; `c.rows i j` por todos lados). Un `abbrev` las pierde y obliga a reescribir cada prueba. Con `structure` la migración es definicional.

El caso JAM es `Chain (Token Unit) 3 k`.

#### 5.5.2. `OrbitEquiv` con `P`, `K` variables

```lean
-- En Orbits/Equivalence.lean
variable {Σ : Type} {r k : ℕ} [Group P] [Group K]
         [MulAction P (Fin r)] [MulAction K Σ] [MulAction K (Fin k)]

def OrbitEquiv (a b : Chain Σ r k) : Prop :=
  ∃ g : P × K, g • a = b

-- En Instances/JAM/
abbrev JamEquiv (o : OptionType) :=
  OrbitEquiv (P := Equiv.Perm (Fin 3))
             (K := Multiplicative (ZMod 2))
```

**Nota técnica**: `[MulAction K (Fin k)]` (NO `[MulAction K (Chain ...)]`) es lo correcto. Para JAM, `K = Z/2` actúa sobre `Fin k` por `1 ↦ Fin.rev`:

```lean
-- En Instances/JAM/Action.lean
instance : MulAction (ZMod 2) (Fin k) where
  smul c i := if c = 0 then i else Fin.rev i
  one_smul i := by simp
  mul_smul c d i := by
    fin_cases c <;> fin_cases d <;> simp [Fin.rev_rev]
```

Y sobre `Σ = Token Unit` por `Token.sign`. Las operaciones `flip`, `sign`, `rowSignInvolution`, `Z2.action` viven **todas** en `Instances/JAM/`, no en `Core/`: son la realización JAM de `h • a`, no operaciones abstractas.

#### 5.5.3. `cols` sobre `Fin r`, no `Fin 3`

```lean
-- En Orbits/Columns.lean
def Chain.column (a : Chain Σ r k) (j : Fin r) : Column Σ k :=
  fun i => a i j

def Chain.cols (a : Chain Σ r k) : Multiset (Column Σ k) :=
  Finset.univ.val.map a.column
```

La prueba de `jamEquiv_iff_cols` sigue siendo para `r = 3` (lo que el paper necesita), pero `cols` ya es `Fin r`. La generalización futura es un `sorry` menos.

Costo total §5.5: 1 semana.

### 5.6. Reorganización de directorios

Ver §6.

---

## 6. Estructura de directorios

La estructura actual es plana. La estructura nueva separa capas. Cada entrada es un archivo o directorio, indentado dos espacios por nivel:

```
ColumnarGSets/
  Core/
    Chain.lean
    Action.lean
    ColumnarGSet.lean
  Orbits/
    Equivalence.lean
    Columns.lean
    Characterization.lean
  Canonical/
    Order.lean
    Kappa.lean
    Optimal.lean
    Computable.lean
  Burnside/
    SubgroupClasses.lean
    Marks.lean
    Enumeration.lean
    Refinements.lean
    Chirality.lean
  Instances/
    JAM/
      Tokens.lean
      ValidRows.lean
      Groups.lean
      Action.lean
      Chains.lean
      FixedPoints.lean
      ClosedForms.lean
      BPLBU.lean
  Theory/
    Alphabets/
  Test/
    Test.lean
```

Roles de cada capa:

- **Capa 1 (`Core/`)**: teoría general. `Σ`, `K`, `P`, `r`, `k` libres. **No menciona** `Token`, `Atom`, `OptionType`, JAM.
- **Capa 2 (`Orbits/`)**: caracterización de órbitas. Idem.
- **Capa 3 (`Canonical/`)**: forma canónica, optimalidad, versión computable. Idem.
- **Capa 4 (`Burnside/`)**: enumeración. El armazón es abstracto; la tabla de marcas se instancia a `G = S₃ × Z/2` (es lo que el paper pide).
- **Capa 5 (`Instances/JAM/`)**: aquí se instancia todo: `Σ := Token Unit`, `K := Z/2`, `P := S₃`, `r := 3`.
- **Capa 6 (`Theory/`)**: vacía. Reservada para la teoría de alfabetos.

Los tres hooks (`Chain`, `OrbitEquiv`, `cols`) están en `Core/` y `Orbits/` con variables libres. Los checks de §10 verifican que las firmas son las correctas.

---

## 7. Qué no se hace ahora (los "no-hooks")

Para que la puerta quede abierta, **no** se construye la teoría de alfabetos. Estos cuatro elementos **no** se definen en este repo:

- `IsCanonicalAlphabet`: la teoría de alfabetos lo definirá en `Theory/Alphabets/` importando `Core/`. En este repo no existe.
- `P < S_r`: el artículo restringe a `P = S_r` (Remark `rem:P-vs-Sr`). La formalización también. La teoría de alfabetos generalizará, pero eso requiere teoría nueva que no está aquí.
- Tabla de marcas abstracta: el artículo calcula la tabla de `S₃ × Z/2` explícitamente (10 clases). La teoría de alfabetos no necesita tabla de marcas.
- Formas cerradas generales: el artículo da formas cerradas para las 4 opciones binarias. La generalización es el segundo paper, no este.

Lo único que se hace es dejar `Chain`, `OrbitEquiv` y `cols` con variables libres (§5.5). Todo lo demás se queda como está.

---

## 8. Mapa paper → Lean

| Sección del paper | Archivo Lean | Capa |
|---|---|---|
| §3 Def. 3.1 (`def:alphabet`) | `Core/ColumnarGSet.lean` | 1 |
| §3 Def. 3.3 (`def:columnar`) | `Core/ColumnarGSet.lean` | 1 |
| §3 Lemma 3.5 (`lem:commute`) | `Core/Action.lean` | 1 |
| §3 Remark `rem:P-vs-Sr` | `Core/Chain.lean` (P como parámetro) | 1 |
| §4 Def. 4.1 (`def:equiv`) | `Orbits/Equivalence.lean` | 2 |
| §4 Lemma 4.2 (`lem:equiv`) | `Orbits/Equivalence.lean` | 2 |
| §4 Thm 4.4 (`thm:colms`) | `Orbits/Characterization.lean` | 2 |
| §4 Cor. 4.5 (`cor:coset`) | `Orbits/Characterization.lean` | 2 |
| §4 Def. 4.7 (`def:kappa`) | `Canonical/Kappa.lean` | 3 |
| §4 Thm 4.9 (`thm:uniqueness`) | `Canonical/Kappa.lean` | 3 |
| §4 Thm 4.11 (`thm:kappa_optimal`) | `Canonical/Optimal.lean` | 3 |
| §5 Lemma 5.2 (`lem:subgroups`) | `Burnside/SubgroupClasses.lean` | 4 |
| §5 Prop. 5.3 (`prop:tables`) | `Burnside/Marks.lean` | 4 |
| §5 Lemma 5.4 (`lem:fixed`) | `Instances/JAM/FixedPoints.lean` | 5 |
| §5 Thm 5.7 (`thm:closed`) | `Burnside/Enumeration.lean` + `Instances/JAM/ClosedForms.lean` | 4+5 |
| §5 Prop. 5.10 (`prop:bplbu`) | `Instances/JAM/BPLBU.lean` | 5 |
| §6 (extensiones) | `Instances/JAM/ValidRows.lean` | 5 |
| §7 (algoritmo) | `Canonical/Computable.lean` | 3 |

**Observación**: el artículo enuncia §3–§4 abstractamente y especializa en §5–§6. El Lean actual hace lo opuesto. Corregirlo es el núcleo de este informe.

---

## 9. Orden de ejecución

Nueve pasos, ordenados por dependencia. Los pasos 1–3 son de una semana; el resto son trabajo del paper.

### Semana 1

1. **Eliminar** `Test.lean` y `todos.lean` (§5.1). Sin tocar nada más.
2. **Crear** `Core/`, `Orbits/`, `Canonical/` con `Chain`, `OrbitEquiv`, `cols` con variables libres (§5.5). Mantener `Instances/JAM/` funcionando en paralelo, sin tocar su semántica.
3. **Cerrar** `jamEquiv_iff_cols` (§5.3). Es el `sorry` esencial del paper; desbloquea todo lo demás.

### Semanas 2–3

4. **Hacer κ computable** (§5.4). Refactorizar `Canonical/Order.lean` y `Canonical/Kappa.lean`. Verificar `native_decide` para `S_PL n` con `n ≤ 8`.
5. **Modelar BPL, BU, BBU** en `Instances/JAM/ValidRows.lean`. Repetir `card_X` para cada una.

### Semanas 3–5

6. **`Burnside/SubgroupClasses.lean`** (10 clases de `S₃ × Z/2`) y **`Burnside/Marks.lean`** (tabla de marcas). Es la "chambota" técnica.

### Semanas 5–6

7. **`Burnside/Enumeration.lean`** (Thm 5.7) con `native_decide` para `k ≤ 8` + inducción sobre la paridad.

### Semana 6

8. **`Instances/JAM/BPLBU.lean`** (Prop 5.10) vía marcas de `v`.

### Semana 7

9. **`#print axioms` limpio**, README, DOI Zenodo, `lake build` verificado.

La teoría de alfabetos **no entra en este orden**. Cuando termine el paper, se abre `Theory/Alphabets/` y se construye encima de `Core/` y `Orbits/` sin tocar nada.

---

## 10. Criterio de "puerta abierta"

Tres checks para verificar que los hooks están bien:

1. **`#check @Chain`**: la firma debe ser `(Σ : Type) → (r k : ℕ) → Type`, sin `OptionType` ni `Atom`.
2. **`#check @OrbitEquiv`**: la firma debe tener `[Group P] [Group K] [MulAction P (Fin r)] [MulAction K Σ]`, sin `S₃ × Z/2` fijo.
3. **`#check @Chain.cols`**: la firma debe ser `Chain Σ r k → Multiset (Column Σ k)`, con `r` libre (no `Fin 3`).

Si los tres pasan, la teoría de alfabetos se conecta sin refactorizar. Si alguno falla, se corrige antes de continuar.

---

## 11. Convenciones de codificación

- **Variables libres en `Core/` y `Orbits/`**: usar `variable {Σ : Type} {r k : ℕ} [Group P] [Group K] ...` al inicio de cada archivo.
- **Instancias JAM solo en `Instances/JAM/`**: `abbrev ChainJAM k := Chain (Token Unit) 3 k`, `abbrev JamEquiv := OrbitEquiv (P := ...) (K := ...)`.
- **Orden y computabilidad**: definir `chainLexLe` y `tokenLexLe` explícitamente. **No usar** `Pi.instLinearOrder` ni `Finset.min'` (ambos son `noncomputable` en Mathlib4).
- **`structure` vs `abbrev`**: `Chain` es `structure` (necesita `Chain.ext`, `.rows`, `CoeFun`). `Row`, `Column` son `abbrev`.
- **`Fintype`**: `structure Chain` con `deriving Fintype`. `Row` y `Column` heredan de la instancia de `Pi`.
- **`noncomputable`**: solo donde sea inevitable (por ejemplo, `XPL n := { c : Chain (Token Unit) 3 n // ValidChainPL c }` con `Subtype.fintype` requiere `Classical`). En `Core/`, `Orbits/`, `Canonical/`, cero `noncomputable` salvo `Fintype` de `Subtype`.

---

## 12. Estado actual

### Lo que ya está

- `Basic.lean`: `Token`, `OptionType`, `Chain`, `Row`, `Token.sign`. **`Chain` tiene `o : OptionType` horneado** (punto 1.1 del informe; hay que generalizarlo a `Chain Σ r k`).
- `GroupAction.lean`: `G`, `card_G`, `Chain.flip`, `Chain.sign`, `Chain.rowSignInvolution`, `Z2.action`, `MulAction G (Chain o Atom k)`. **Aquí vive todo lo JAM que debería ir a `Instances/JAM/`.**
- `Equivalence.lean`: `JamEquiv`, `jamEquiv_equivalence`.
- `Canonical.lean`: `LinearOrder` (`noncomputable`), `κ`, `κ_eq_iff`. **Aquí está el `noncomputable` que bloquea `native_decide`.**
- `ColumnMultisets.lean`: `Column`, `Chain.column`, `Chain.cols`, `v`, `jamEquiv_iff_orbit_union`, `jamEquiv_iff_cols` (`sorry`).
- `KappaOptimal.lean`: `κS₃`, `κ_eq_min_κS₃`.
- `Valid.lean`: `AtomPL`, `ValidRowPL`, `XPL`, `card_XPL`.
- `Burnside.lean`: `burnside_G`, `card_orbits_formula`, `S_PL`.

### Lo que falta

- Los tres hooks (§5.5).
- `κ` computable (§5.4).
- `jamEquiv_iff_cols` sin `sorry` (§5.3).
- BPL, BU, BBU en Lean.
- Tabla de marcas (§9 paso 6).
- Formas cerradas (§9 paso 7).
- BPL/BU isomorfismo (§9 paso 8).

---

## 13. Flujo de trabajo

- **`main`**: paper `Orbits_as_multisets.tex` terminado, formalización JAM estable, sin tocar durante el refactor.
- **`refactor-columnar-gsets`**: rama del refactor. Todo el trabajo nuevo aquí.
- **Arranque**: `git checkout -b refactor-columnar-gsets`
- **Si algo sale mal**: se descarta la rama sin perder `main`.
- **Merge a `main`** solo cuando:
  - Los tres hooks pasan (`#check @Chain`, `#check @OrbitEquiv`, `#check @Chain.cols`).
  - `jamEquiv_iff_cols` está cerrado.
  - `κ` es computable y `native_decide` funciona para `S_PL n`, `n ≤ 8`.
  - `lake build` pasa sin nuevos `sorry`.

---

## 14. Referencias

- `CG-Sets.tex` — artículo, en la raíz del repo.
- `Orbits_as_multisets.tex` — primera formalización, JAM-específica.
- `canonJAM` — implementación Python, DOI:10.5281/zenodo.23720668.
- `Laminar` — suite Rust en desarrollo, DOI:10.5281/zenodo.23628779.

---

*Última actualización: 14 de Noviembre de 2026.*
