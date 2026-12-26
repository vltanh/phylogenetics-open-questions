/* Included after the legacy ROW definition in main.c. */

static int slices[NUMBER * LENGTH + 2][NUMBER + 1];
static int slice_ranks[NUMBER * LENGTH + 2];
static int slice_count;

static void slice_read(const char *name)
{
    char line[NUMBER * 16 + 16];
    FILE *stream = fopen(name, "r");
    int i, rank;

    if (!stream)
        fatal("Cannot open slicing-sites file.");
    if (K < 2)
        fatal("Slicing sites need at least two nonempty sequences.");

    slice_count = 1;
    while (fgets(line, sizeof line, stream)) {
        char *cursor = line, *end;
        rank = 0;
        if (!strchr(line, '\n') && !feof(stream))
            fatal("Slicing-site record is too long.");
        while (isspace((unsigned char)*cursor))
            ++cursor;
        if (!*cursor)
            continue;
        if (slice_count >= NUMBER * LENGTH + 1)
            fatal("Too many slicing sites.");
        for (i = 1; i <= K; ++i) {
            long coordinate = strtol(cursor, &end, 10);
            if (end == cursor || coordinate < slices[slice_count - 1][i] ||
                coordinate > N[i])
                fatal("Slicing coordinates must be ordered, bounded integers.");
            if (*end && !isspace((unsigned char)*end))
                fatal("Slicing coordinates must be separated by whitespace.");
            cursor = end;
            slices[slice_count][i] = (int)coordinate;
            rank += (int)coordinate;
        }
        while (isspace((unsigned char)*cursor))
            ++cursor;
        if (*cursor)
            fatal("Expected exactly one slicing coordinate per sequence.");
        if (rank <= slice_ranks[slice_count - 1])
            fatal("Each slicing site must advance in at least one row.");
        slice_ranks[slice_count++] = rank;
    }
    if (ferror(stream))
        fatal("Could not read slicing sites.");
    fclose(stream);
    rank = 0;
    for (i = 1; i <= K; ++i) {
        slices[slice_count][i] = N[i];
        rank += N[i];
    }
    if (rank <= slice_ranks[slice_count - 1])
        fatal("The terminal slicing site is implicit.");
    slice_ranks[slice_count++] = rank;
}

/* Project each box onto a pair. Intervals on the same row meet at cuts. */
static void slice_faces(void)
{
    int a, b, i, j, first, last, start, finish;
    int column[LENGTH + 1];
    ROW *row;
    for (a = 1; a < K; ++a)
        for (b = a + 1; b <= K; ++b) {
            first = last = 0;
            for (i = 0; i <= N[a]; ++i) {
                while (slices[first + 1][a] < i)
                    ++first;
                while (last + 1 < slice_count - 1 && slices[last + 1][a] <= i)
                    ++last;
                start = slices[first][b];
                finish = slices[last + 1][b];
                for (j = start; j <= finish; ++j)
                    column[j - start] = j;
                row = &face[a][b][i];
                row->width = finish - start + 1;
                row->column = vector(column, row->width);
            }
        }
}

static const int *slice_limit(const int *prefix)
{
    int i, rank = 0, lo = 0, hi = slice_count - 1;
    for (i = 1; i <= K; ++i)
        rank += prefix[i];
    while (lo + 1 < hi) {
        int mid = (lo + hi) / 2;
        if (slice_ranks[mid] <= rank)
            lo = mid;
        else
            hi = mid;
    }
    return slices[hi];
}

static int slice_pair_cost(int i, int j, const int *before,
                           const int *prefix, const int *after)
{
    int x = after[i] - prefix[i], y = after[j] - prefix[j];
    int previous_x = prefix[i] - before[i], previous_y = prefix[j] - before[j];
    int end_i = prefix[i] == 0 || prefix[i] == N[i];
    int end_j = prefix[j] == 0 || prefix[j] == N[j];
    unsigned char a = x ? S[i][after[i]] : DASH;
    unsigned char b = y ? S[j][after[j]] : DASH;

    if (slice_true_free) {
        if ((x && !y && end_j) || (!x && y && end_i))
            return 0;
    } else if (gflag) {
        if (end_i)
            previous_x = x = 2;
        if (end_j)
            previous_y = y = 2;
    }
    return D[a][b] + T[previous_x][previous_y][x][y];
}

static int slice_step(const int *before, const int *prefix, const int *after)
{
    int i, j, cost = 0;
    for (i = 1; i < K; ++i)
        for (j = i + 1; j <= K; ++j)
            cost += scale[i][j] * slice_pair_cost(i, j, before, prefix, after);
    return cost;
}

/* Bound the original int heap and supply the cost of a feasible incumbent. */
static int slice_upper(void)
{
    int before[NUMBER + 1], prefix[NUMBER + 1], after[NUMBER + 1];
    const int heap_limit = (INT_MAX - (int)sizeof(HEAP)) / (int)sizeof(EDGE *) - 1;
    long long max_pair = 0, max_step = 0;
    int gap_max = G, i, j, s, t, cost = 0;

    if (G < 0 || G > INT_MAX / 2)
        fatal("Sliced search requires a supported nonnegative gap opening.");
    for (i = 0; i < SIGMA; ++i)
        for (j = 0; j < SIGMA; ++j) {
            if (D[i][j] < 0)
                fatal("Sliced search requires nonnegative residue costs.");
            if (D[i][j] > max_pair)
                max_pair = D[i][j];
        }
    max_pair += gap_max;
    if (max_pair * slice_ranks[slice_count - 1] > INT_MAX)
        fatal("A projected score may exceed the legacy integer range.");
    for (i = 1; i < K; ++i)
        for (j = i + 1; j <= K; ++j) {
            if (scale[i][j] < 0)
                fatal("Sliced search requires nonnegative pair weights.");
            max_step += max_pair * scale[i][j];
            if (max_step > INT_MAX / 2)
                fatal("Weighted step cost exceeds the legacy integer range.");
        }

    for (i = 1; i <= K; ++i) {
        before[i] = -1;
        prefix[i] = 0;
    }
    for (s = 1; s < slice_count; ++s) {
        for (t = 0; t < LENGTH; ++t) {
            int advance = 0, weight;
            for (i = 1; i <= K; ++i) {
                int move = prefix[i] < slices[s][i];
                advance |= move;
                after[i] = prefix[i] + move;
            }
            if (!advance)
                break;
            weight = slice_step(before, prefix, after);
            if (weight > heap_limit - cost)
                fatal("Sliced incumbent exceeds the legacy heap range.");
            cost += weight;
            for (i = 1; i <= K; ++i) {
                before[i] = prefix[i];
                prefix[i] = after[i];
            }
        }
    }
    return cost;
}
