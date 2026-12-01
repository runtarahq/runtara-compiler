# Linking: the runtime module and emitted code as one module

The result of milestone M3 in `plan.md`, measured on 2026-12-01.

## The question and the answer

Can one prebuilt runtime module and the functions the compiler emits become
one wasm core module, in pure Rust, at acceptable cost?

**Yes.** The linker is `crates/runtara-compiler/src/link.rs`, about 700
lines over `wasmparser` and `wasm-encoder`, with no subprocess. A linked
program is 0.6 to 0.8 MB, links in about 5 ms, and wasmtime compiles it in
15 to 30 ms on all threads of the test machine, or 120 to 240 ms on one.
The plan goes on with this design; its alternative, a separately linked
runtime component, is not needed.

What "acceptable" was judged against is a guess: Runtara's own figures do
not exist yet (task R1), so nothing here is compared with the current
pipeline.

## The method

A runtime module is one that Rust built: the runtime, perhaps a plug, and
the exports of `runtara_lisp_rt::abi`. The linker takes it apart and writes
it again, changed in five ways. Three more were added on 2026-12-02 for an
embedder whose runtime module answers effects, has an entry, or calls
functions it was not built with: see "Joining the two halves".

1. **Imports are added.** The program's imports go after the runtime's own
   and ahead of every function the module defines. That moves the index of
   every defined function, so every function body is read and written again
   with its calls renumbered. `wasm-encoder`'s `Reencode` does the reading
   and writing; the linker supplies the new index for each function.
2. **Unreached functions are left out.** See "Pruning".
3. **The program's functions are appended** after the runtime's.
4. **The program's constants are added** as one data segment. See "Where
   constants live".
5. **The exports are replaced.** The linked module exports the memory and
   what the program exports. The runtime's `rt_*` exports are for the
   program, not for the embedder, and are dropped; that is also what lets a
   function be left out.

Custom sections are dropped, the name section among them, since its indices
would be wrong. The plain runtime module is built stripped and has none.

### How emitted code names a function

The compiler does not know final indices when it emits, because they depend
on what linking keeps. It asks `Program` for an index and uses that in its
`call` instructions:

- `Program::import(module, name, signature)`: a function the linked module
  imports;
- `Program::runtime("rt_op_add")`: a function the runtime module exports;
- `Program::declare(signature)`: one of the program's own, given a body
  later with `define`, so functions can call one another.

The three kinds are numbered in ranges that cannot meet. Linking reads each
emitted body back and puts the final index in place of each. Reading emitted
code back costs little: it is small beside the runtime.

### What the linker needs of a runtime module

It refuses a module that does not have these:

- exactly one memory, 32-bit;
- imports that are all functions;
- element segments that list function indices (not expressions);
- for a program that hands a function through the table: exactly one table,
  of functions, that starts empty of expressions.

A module Rust builds for `wasm32-unknown-unknown` has them.

### Joining the two halves

Each half can ask the embedder for a function: the program imports its
effects, and a runtime module imports what its plug needs. Either can be
given by the other half instead, and then nothing is imported.

- **A program import the runtime module answers.** `Program::answered(module,
  name, signature)` gives the runtime module's export named `module.name`
  when there is one, to call as any runtime export; when there is none the
  compiler imports the function. The compiler asks for every import it would
  make.
- **A runtime import the program answers.** A function the runtime module
  imports from the module `runtara` is the function the program exports
  under the import's name. The import is left out of the linked module, and
  every function index after it moves down, which the re-encoding already
  handles.
- **A runtime export kept.** `Program::keep(name)` has the linked module
  export the runtime module's function `name`, and makes it a root of
  pruning beside what the program reaches.

- **A program import in the runtime's table.** `Program::handed(module, name,
  signature)` imports a function and gives its index in the runtime module's
  function table: a number, known before linking, that emitted code passes
  to a runtime function, which calls the import through the table. The
  places are past the runtime module's own, in the order asked: the table's
  size grows by their number, and one element segment more fills them. What
  the table held it holds where it held it, so the runtime's own function
  pointers are unchanged. A function handed again has the place it had.

`Program::import` gives one import for one module and name, however often it
is asked; asked with two signatures, linking fails.

The first two joins check that the function has the parameters and results it is
called with, and linking fails when it has not. A handed function's
signature is the embedder's word: a runtime function that calls it as
another traps at the call, as `call_indirect` checks the type. The tests are
`crates/runtara-compiler/tests/joining.rs`, over a runtime module written by
hand, and `examples/embedder`, over a real one.

Custom sections are still dropped. An embedder that makes a component of the
linked module embeds the component's type itself, after linking.

## Pruning

A runtime function is kept if the program can reach it: from the exports the
program asked for, those it asked to keep and the start function, following
every `call` and `ref.func`.

A call through the table (`call_indirect`) is the limit. Which function it
reaches is a number computed at run time, and nothing in the module says
which numbers a function can produce. So the rule is: once any kept function
calls through the table, every function the table holds is kept, with all it
reaches.

- The plain runtime module has 2,403 functions; 321 are in its table.
- A program of one operator keeps 1,321: the table's functions and what they
  reach are more than half the module.
- A table entry for a function that was left out would hold a function that
  traps. With this runtime the case does not arise, since the table is
  always reached.

The data cannot be pruned at all: nothing says which function reads which
bytes. It is 377 KB of the module's 873 KB, not broken down here; the
time-zone data is in it.

One change to the runtime came out of this. Its exports passed each
operator's function to a shared helper as a pointer, which put all 103
operators in the table and made pruning keep 2,086 of 2,404 functions. The
helper is now generic and inlined, so each export calls its operator
directly.

What would shrink the kept set further is fewer functions in the table:
less `dyn` and fewer function pointers in the runtime and its dependencies.
That was not tried.

## Where constants live

**In pages added to the memory, just past the runtime's own.**

The runtime module's memory starts at 22 pages: its stack, then its data.
Rust's allocator on this target gets memory only by growing the memory, so
everything it hands out is past whatever the memory's size was at the start.
The linker raises the starting size by the pages the program's constants
need and places them at the old end: address 1,441,792 for this runtime.

- The address is known before the compiler emits
  (`Runtime::constants_base`), so emitted code holds plain addresses.
- The constants are one active data segment: no code runs to set them up.
- `Program::constant(bytes)` gives the address of bytes the program reads,
  such as a literal's text. `Program::scratch(len)` gives zeroed memory the
  program writes, such as the handles of a call's arguments.
- One scratch area for arguments is enough for straight-line code: the
  arguments are evaluated into locals first and written just before the
  call, and the runtime does not call back into emitted code.

That the allocator never uses memory below the starting size is the
assumption this rests on. It was tested, not read from the allocator's
source: a linked program allocates 20 MB after start and its constants are
unchanged (`constants_are_not_overwritten_as_the_heap_grows`).

The alternative, asking the runtime for memory at start and copying
constants in, makes every constant's address a run-time value. It is not
needed while the assumption holds.

## The numbers

Machine: Apple M3 Max, 16 cores, macOS. Rust 1.99.1, wasmtime 50.0.3. The
runtime module is `runtara-rt-plain` built with the `wasm-release` profile.
Reproduce with:

    cargo run --release -p runtara-compiler --example linking_measure

Times are medians of 5 to 15 runs on a machine doing other work, and moved
by about a tenth between runs. Two figures moved more and are given with
both values.

### The runtime module

| | |
|---|---|
| Size | 873 KB |
| Functions | 2,403, of which 321 are in the table |
| Code | 440 KB |
| Data | 377 KB |
| Memory at start | 22 pages |

### Size and link time

The programs are emitted by hand (`tests/common/mod.rs`), as the compiler
will emit them. "Compiled" is the size of wasmtime's serialised module.

| Program | Functions kept | Runtime code | Module, pruned | Module, not pruned | Compiled, pruned | Link time |
|---|---|---|---|---|---|---|
| one operator: `(+ 20 22)` | 1,321 of 2,403 | 208 KB | 587 KB | 821 KB | 1,226 KB | 4.4 ms |
| a loop: count to n | 1,334 of 2,403 | 209 KB | 589 KB | 821 KB | 1,226 KB | 4.3 ms |
| time with a zone | 1,736 of 2,403 | 297 KB | 677 KB | 821 KB | 1,514 KB | 5.3 ms |
| every operator | 2,187 of 2,403 | 403 KB | 784 KB | 822 KB | 1,755 KB | 6.4 ms |

Link time includes taking the runtime module apart, which an embedder
compiling many programs would do once.

### wasmtime compile time per program

A new engine each time, so nothing is reused.

| Program | One thread, optimised | All threads, optimised | One thread, not optimised | All threads, not optimised |
|---|---|---|---|---|
| one operator | 121 ms | 16 ms | 95 ms | 14 ms |
| a loop | 122 ms | 16 ms | 96 ms | 14 ms |
| time with a zone | 167 ms | 22 ms | 132 ms | 18 ms |
| every operator | 220 ms | 27 ms | 174 ms | 22 ms |
| not pruned | 240 ms | 29 ms | 189 ms | 24 ms |

Pruning halves the compile time of a small program. Turning Cranelift's
optimisation off saves about a fifth.

### The incremental compilation cache

wasmtime can keep each function's compiled code under a key and reuse it
(`Config::enable_incremental_compilation`). One thread, optimised.

| Program | No cache | Empty cache | Same module again | After a different program |
|---|---|---|---|---|
| one operator | 122 ms | 133 ms | 47 ms | 47 ms |
| a loop | 121 ms | 135 ms | 48 ms | 47 ms |
| time with a zone | 167 ms | 188 ms | 64 ms | 113 ms |
| every operator | 220 ms | 244 ms | 86 ms | 173 ms |
| not pruned | 240 ms | 267 ms | 93 ms | 195 ms |

- Filling the cache costs about a tenth more than not having one.
- A full hit still costs about 40% of a cold compile: the module is read
  and every function is keyed before the cache can answer.
- "After a different program" is the case that matters, and there the cache
  helps only as far as the two programs kept the same functions. The
  different program here is the loop: it shares nearly everything with "one
  operator" and much less with the rest.
- Two different programs linked **without** pruning share every runtime
  function: the second compiled in 93 ms on one thread with the first's
  cache. That is better than not pruned and uncached (240 ms), and also
  better than pruned and uncached (121 to 220 ms).
- On all threads the same case took 19 ms in one run and 46 ms in another,
  against 29 ms with no cache. No gain can be claimed there.

### Time per operator call

- In the linked module, one iteration of a counting loop is four calls into
  the runtime (enter a scope, `+` on two integers, leave the scope keeping
  one handle, release one handle): 320 ns in two runs and 510 ns in a
  third. So 80 to 130 ns a call.
- On the host, `+` on two integers called directly: 61 ns.
- `count` of a vector of 10,000 integers: 40 µs a call in the module. The
  call copies the vector out of the handle table, as `plan.md` records under
  M2; the host takes 31 µs when made to copy the same way. This is the cost
  of copying, not of counting.

What a call spends its time on was not broken down.

## The choice

1. **Merge, as the plan designed.** One module, one memory, plain core
   imports and exports.
2. **Prune by default.** It costs nothing at link time, takes a quarter off
   the size of a small program and halves its compile time.
3. **Constants in added pages**, at addresses fixed at link time.
4. **Do not turn on the incremental cache here.** It is the embedder's
   setting, not the compiler's, and its gain depends on how the embedder
   compiles: it helps most on one thread with pruning off, and not
   measurably on all threads. An embedder that compiles on few threads
   should measure pruning off with the cache on, which `link` allows.

## What M4 should know

- The linker is ready to use: `Runtime::parse`, `Program`, `link`.
- Emitted code needs a scratch area for call arguments; `Program::scratch`
  provides it.
- The linked module no longer exports `rt_*`. A program that returns a value
  to the host must export its own way to read it. The hand-emitted programs
  return the address and length of a JSON text in one `i64`; the compiler's
  entry point is M4's and M5's to settle.
- A trap in the runtime has no function names to show, since custom sections
  are dropped. Keeping a name section means renumbering it, which is not
  done.
- Every operator call copies its arguments. The plan's M6d, part C, removes
  that.

## Not done

- No comparison with Runtara's current pipeline: R1's baselines do not
  exist.
- One machine, one operating system. Compile times on the hardware Runtara
  runs on were not measured.
- A runtime module with a plug, which has imports of its own, was not
  linked here. M5 links the durable module, which has two.
- The data was not broken down by what it is.
- Reducing the table was not tried.
