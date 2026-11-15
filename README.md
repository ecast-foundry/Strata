# Columnar G-Sets — Formalización en Lean 4

Formalización en Lean 4 + Mathlib del artículo **`CG-Sets.tex`**
(*Orbits of Columnar G-Sets: Canonical Forms, Burnside Enumeration, and the JAM Case Study*, Castillo).

---

## 1. Estado actual

**Cero `sorry`. Cero warnings.** `lake build` completa en `3155 jobs`.

```
$ lake build
Build completed successfully (3155 jobs).
```

---

## 2. Estructura del proyecto

```
ColumnarGSets/
  Core/
    Chain.lean          Chain A r k (A, r, k libres, sin OptionType)
    Action.lean         MulAction (P x K) (Chain A r k) (P, K libres)
    Order.lean          chainLexLe computable (piLexLe + chainLexLe_go)
  Orbits/
    Columns.lean        Chain.column, Chain.cols (sobre Fin r)
    Equivalence.lean    OrbitEquiv (P, K libres)
  Canonical/
    Computable.lean     kappaComputable con foldr
  Instances/
    JAM/
      Instances.lean    JAMK = Bool, LinearOrder (Token Unit), allElems (12)
      ClosedForms.lean  Verificacion numerica S_PL n (n = 2, 3, 4)
  ListPermEquiv.lean    CONTRIBUCION: puente List.Perm -> Equiv.Perm (n=3)
  ColumnMultisets.lean  jamEquiv_iff_cols (Teorema 3.10)
  Canonical.lean        kappa, kappa_eq_iff (Teorema 3.9)
  KappaOptimal.lean     kappa = min (kappaS3 a) (kappaS3 (v.a)) (Teo 3.11)
  Valid.lean            Modelo semantico PL (XPL, card_XPL)
  Burnside.lean         Lema de Burnside, S_PL
```

---

## 3. Contribución propia: `ListPermEquiv.lean`

El corazón de esta formalización es el **puente `List.Perm` → `Equiv.Perm`**
para tamaño 3. **Mathlib4 no lo tiene** (`List.Perm.equiv` no existe), así que
lo construimos nosotros:

```lean
lemma exists_perm_of_list_perm_3 [DecidableEq α] (a b : Fin 3 → α)
    (h : List.Perm [a 0, a 1, a 2] [b 0, b 1, b 2]) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, a (π.symm i) = b i
```

### Estrategia: 5 casos por multiplicidad

La prueba se desdobla según el patrón de igualdades en `b`:

1. **Constante** (`b 0 = b 1 = b 2`): cerrado con `Equiv.Perm.refl`.
2. **Dos iguales** (`b 0 = b 1 ≠ b 2`): 3 subcasos sobre la posición del
   único, cerrados con `perm012.symm`, `Equiv.swap 1 2` o `1`.
3. **Dos iguales** (`b 1 = b 2 ≠ b 0`): 3 subcasos, análogo al caso 2.
4. **Dos iguales** (`b 0 = b 2 ≠ b 1`): 3 subcasos, análogo al caso 2.
5. **Todos distintos**: `Classical.choose` + `Equiv.ofBijective`.

En cada caso, la técnica clave es **localizar el único** (el valor de `b` que
aparece una sola vez) en `a` mediante el argumento de conteo:
`[a].count x = [b].count x`, así que el valor único en `b` aparece una vez
en `a`, y los otros dos valores de `a` son el duplicado.

### Helpers auxiliares

- `perm012 : Equiv.Perm (Fin 3)` — el 3-ciclo `(0 → 1, 1 → 2, 2 → 0)`.
- `loc : ∀ i, ∃ j, a j = b i` — todo `b i` aparece en `a`.
- `mk : Function.Injective f → (∀ i, a (f i) = b i) → ∃ π, ...` — empaqueta.

### Uso en el teorema principal

`exists_perm_of_list_perm_3` se usa en `ColumnMultisets.lean`:

```lean
lemma exists_perm_of_cols_eq (a b : Chain o Atom k)
    (h : Chain.cols a = Chain.cols b) :
    ∃ π : Equiv.Perm (Fin 3), ((π, 1) : G) • a = b
```

Que a su vez cierra `jamEquiv_iff_cols` (Teorema 3.10 del paper), el último
`sorry` estructural del proyecto.

---

## 4. Decisiones de diseño

### 4.1. `JAMK = Bool` (en lugar de `Multiplicative (ZMod 2)`)

`ZMod 2` arrastra la instancia `Field` (`noncomputable`), que bloquea
`native_decide` y `decide`. `Bool` con `Bool.xor` es nativo, decidible, y no
requiere `Classical`. La estructura de grupo es isomorfa a `ZMod 2`.

### 4.2. `Z2.plSmul` trivial (PL vs BU)

El artículo distingue **PL** (planar) de **BU** (buckled) por la acción de `K`
sobre tokens:

- **PL**: `K` solo flipea índices de fila. **Identidad sobre tokens.**
- **BU**: `K` flipea filas **y** sign-flipea tokens.

El módulo actual implementa la acción **PL**. El sign flip es específico de
BU y requiere una instancia alternativa.

### 4.3. `chainLexLe` por composición de `piLexLe`

`chainLexLe` se define recursivamente sobre `k`, con `piLexLe` en cada fila.
Reutiliza las 4 propiedades de `piLexLe` (`refl`, `antisymm`, `total`,
`trans`) en `chainLexLe_*`, evitando duplicar pruebas.

### 4.4. `kappaComputable` con `foldr`

La versión computable de `κ` usa `List.foldr` sobre `allElems` (lista
explícita de 12 elementos de `JAMP × JAMK`), en lugar de `Finset.min'`
(que es `noncomputable`).

---

## 5. Estado por teorema del paper

| Teorema | Archivo | Estado |
|---|---|---|
| Lema 3.2 (`G ≅ S₃ × ℤ/2`, `\|G\| = 12`) | `GroupAction.lean` | ✅ |
| Lema 3.5 (`~` es equivalencia) | `Equivalence.lean` | ✅ |
| Teo 3.9 (unicidad de `κ`) | `Canonical.lean` | ✅ |
| Teo 3.10 (`jamEquiv_iff_cols`) | `ColumnMultisets.lean` | ✅ **cerrado** |
| Teo 3.11 (parte estructural) | `KappaOptimal.lean` | ✅ |
| Burnside general | `Burnside.lean` | ✅ |
| Teo 5.7 (formas cerradas) | `ClosedForms.lean` | ✅ (n=2,3,4) |
| Modelo semántico PL | `Valid.lean` | ✅ |
| **Puente `List.Perm → Equiv.Perm`** | `ListPermEquiv.lean` | ✅ **contribución** |

---

## 6. Deuda documentada

### 6.1. `native_decide` para `n = 5..8`

Los valores `S_PL 5 = 25`, `S_PL 6 = 70`, `S_PL 7 = 196`, `S_PL 8 = 574` del
Teorema 5.7 quedan pendientes. Actualmente verificados con `decide` solo
`n = 2, 3, 4` (`2, 4, 10`).

**Bloqueo**: `native_decide` requiere `lean_exe` con `supportInterpreter := true`
en `lakefile.toml`. La configuración no está resuelta todavía (Lake 4.35 tiene
peculiaridades con `defaultTargets` y nombres de módulo).

**Alternativa**: precomputar los valores externamente (Python) y añadir como
`example` con `decide` sobre literales.

### 6.2. Modelo BU con sign flip

La instancia `Z2.plSmul` es trivial (PL). Para BU, se necesita una instancia
alternativa con `signSmul` real:

```lean
abbrev Z2.signSmul (c : JAMK) (t : Token Unit) : Token Unit :=
  if c = false then t else t.sign
```

Requiere una copia de `Instances.lean` con `K` que sign-flipea, y validación
numérica de `S_BU n`.

### 6.3. Lemas estructurales de `chainLexLe`

`chainLexLe_antisymm`, `chainLexLe_total`, `chainLexLe_trans` sobre
`Chain A r k` **no están probados**. Son composición de los `piLexLe_*`
correspondientes (misma estrategia), pero requieren ~1 hora de iteraciones.

No bloquean `native_decide` ni la validación numérica; solo bloquean la
instancia `LinearOrder (Chain A r k)`.

### 6.4. Instancia `LinearOrder (Chain A r k)`

Depende de los 3 lemas anteriores. La API de `LinearOrder` en Lean 4.35
cambió (`lt_iff_le_not_ge` vs `lt_iff_le_not_le`), lo que complica la
construcción manual. Se pospone hasta cerrar 6.3.

---

## 7. Comandos

```bash
# Build (3155 jobs, cero sorry, cero warnings)
lake build

# Verificar que no hay sorry
grep -rn "sorry" ColumnarGSets/

# Diagnóstico de numOrbitsPL
lake env lean ColumnarGSets/Instances/JAM/Diagnose.lean
```

---

## 8. Historia de la formalización

- **Fase A**: migración al sistema de módulos; estructura general.
- **Fase B**: `Core/Action.lean`, `Orbits/Equivalence.lean`.
- **Fase C**: `Core/Order.lean`, `Canonical/Computable.lean`.
- **Fase D**: `Instances/JAM` (PL, `n = 2, 3, 4` verificados).
- **Cierre**: `ListPermEquiv.lean` (contribución propia) + `jamEquiv_iff_cols`.

Cada fase consolidó el progreso con un commit. La fase final (cierre del
último `sorry`) es el hito estructural del proyecto.

---

