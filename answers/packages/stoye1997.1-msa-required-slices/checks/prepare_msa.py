"""Apply the slice extension to the pinned NCBI MSA 2.1 archive."""

from hashlib import sha256
from io import BytesIO
from pathlib import Path
from subprocess import check_output
from sys import argv
from tarfile import open as open_tar


ARCHIVE_SHA256 = "b162b206bb6f47971cb6f1b6b7093eac19d96f45ed1d6268bf57fe983ce61976"
FILES = ("main.c", "faces.c", "bias.c", "primer.c", "ecalc.c", "fixer.c", "defs.h", "makefile")


def replace_once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"Cannot find a unique upstream anchor for {before!r}")
    return text.replace(before, after, 1)


def extend_main(text):
    changes = (
        ("#include <sys/time.h>", "#include <sys/time.h>\n#include <limits.h>\n#include <ctype.h>"),
        (
            "void\tmain(), data(),",
            "void\tdata(),",
        ),
        (
            "void main(argc, argv)",
            "int main(argc, argv)",
        ),
        (
            "struct timeval starttime, endtime;",
            """static const char *slice_file;
static int slice_true_free;
static void slice_read(const char *);
static void slice_faces(void);
static const int *slice_limit(const int *);
static int slice_pair_cost(int, int, const int *, const int *, const int *);
static int slice_step(const int *, const int *, const int *);
static int slice_upper(void);

struct timeval starttime, endtime;""",
        ),
        (
            " [-f <fixer file>] <input filename>\"",
            " [-f <fixer file>] [-z <sites> [-t]] <input filename>\"",
        ),
        (
            "\t    else if ( (*argv)[1] == 'f' ) {",
            """            else if ( (*argv)[1] == 'z' ) {
              if (argc < 2 || slice_file)
                fatal("Expected one slicing-sites filename.");
              ++argv;
              --argc;
              slice_file = *argv;
            }
            else if ( (*argv)[1] == 't' ) slice_true_free = 1;
\t    else if ( (*argv)[1] == 'f' ) {""",
        ),
        ("\tstream = NULL;", "\tstream = NULL;\n        Fname[0] = '\\0';"),
        (
            "\tdata(stream,must_open(Fname,\"r\"));    /* get input sequences */",
            """        if (!Fname[0])
          fatal("An input sequence filename is required.");
        if ((slice_true_free && !slice_file) ||
            (slice_file && (!mflag || fflag || !eflag || delta >= 0 ||
                            (slice_true_free && !gflag))))
          fatal("Invalid sliced search flags. Use -z with optional -t, -b, -g, -c, or -o.");
        data(stream,must_open(Fname,"r"));    /* get input sequences */
        if (slice_file) {
          slice_read(slice_file);
          eflag = 0;
        }""",
        ),
        (
            "\tif (!eflag) {\n\t\tefile",
            "\tif (!eflag && !slice_file) {\n\t\tefile",
        ),
        (
            "\t\tfaces();\n\t\tFREE(vv[0]);",
            """                if (slice_file) {
                  slice_faces();
                  Lower = 0;
                  Upper = slice_upper();
                  delta = Upper;
                } else
                  faces();
\t\tFREE(vv[0]);""",
        ),
        (
            "\t\tUpper=Lower+delta;",
            "\t\tif (!slice_file) Upper=Lower+delta;",
        ),
        (
            '\tprintf("Elapsed time = %7.3f\\n",deltatime);\n}',
            '\tprintf("Elapsed time = %7.3f\\n",deltatime);\n        return 0;\n}',
        ),
        (
            "safe_coord(f->head,r);\n\n\tfor (I=1;I<=K;I++) {",
            """safe_coord(f->head,r);

        if (slice_file)
          d = slice_step(p, q, r);
        else {
\tfor (I=1;I<=K;I++) {""",
        ),
        (
            "\t\t      if (d < difference) {",
            "        }\n\t\t      if (d < difference) {",
        ),
        (
            "COORDINATE\t*A [NUMBER+2];",
            '#include "slices.inc"\n\nCOORDINATE\t*A [NUMBER+2];',
        ),
        (
            "        int     B [NUMBER+1];   /* bound on coordinates of generated vertex */",
            """        int     B [NUMBER+1];   /* bound on coordinates of generated vertex */
        const int *slice_cap = slice_file ? slice_limit(q) : NULL;""",
        ),
        (
            "if (P[I]<B[I])",
            "if (P[I]<B[I] && (!slice_cap || B[I]<=slice_cap[I]))",
        ),
        (
            "\tint     t [2] [NUMBER+1];\n\n\tfor (I=1;I<=K;I++) {",
            """\tint     t [2] [NUMBER+1];

        if (slice_file) {
          for (I=1; I<K; ++I)
            for (J=I+1; J<=K; ++J)
              proj[I][J] += slice_pair_cost(I, J, p, q, r);
          return;
        }
\tfor (I=1;I<=K;I++) {""",
        ),
        (
            '\tif (gflag)\n          printf( "End gaps not penalized.");',
            """        if (slice_file) {
          if (slice_true_free)
            printf("Pair-terminal gap columns are free.\\n");
          else if (gflag)
            printf("Legacy terminal gap opening convention.\\n");
          else
            printf("All-column quasi-natural scoring.\\n");
          printf("Slice-constrained incumbent: %d\\n", Upper);
          printf("Alignment cost: %d\\n", d);
          printf("Sequences  Proj. Cost  Weight\\n");
          for (I=1; I<K; ++I)
            for (J=I+1; J<=K; ++J)
              printf("%3d%4d%12d%9d\\n", I, J, proj[I][J], scale[I][J]);
          return;
        }
\tif (gflag)
          printf( "End gaps not penalized.");""",
        ),
        (" char\t*malloc();\n", ""),
    )
    for before, after in changes:
        text = replace_once(text, before, after)
    return text


def prepare(archive, output):
    compressed = archive.read_bytes()
    if sha256(compressed).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("MSA archive digest differs from the pinned NCBI release")
    payload = check_output(["gzip", "-dc"], input=compressed)
    with open_tar(fileobj=BytesIO(payload)) as zipped:
        originals = {name: zipped.extractfile("msa/" + name).read() for name in FILES}
    source = extend_main(originals.pop("main.c").decode("ascii"))
    originals["makefile"] = originals["makefile"].replace(
        b"main.o : main.c\n", b"main.o : main.c slices.inc\n"
    )
    output.mkdir()
    for name, contents in originals.items():
        (output / name).write_bytes(contents)
    (output / "main.c").write_text(source)
    (output / "slices.inc").write_bytes(Path(__file__).with_name("slices.inc").read_bytes())


if __name__ == "__main__":
    if len(argv) != 3:
        raise SystemExit("usage: prepare_msa.py msa.tar.Z new-directory")
    prepare(Path(argv[1]), Path(argv[2]))
