//2462213
/* Pointers to arrays and multidimensional arrays inside
   structures. */
struct graph {
    int  n;
    char adj[4][4];
};

struct cell { int v; int w; };

struct table {
    struct cell (*rows)[3];
};

static int degree(struct graph *g, int i) {
    int d = 0;
    for (int j = 0; j < g->n; ++j)
        d += g->adj[i][j];
    return d;
}

int main(void) {
    struct graph g = { 4 };
    g.adj[0][1] = g.adj[1][0] = 1;
    g.adj[0][2] = g.adj[2][0] = 1;
    g.adj[2][3] = g.adj[3][2] = 1;

    struct cell storage[6];
    struct table t;
    t.rows = (struct cell (*)[3]) storage;
    for (int r = 0; r < 2; ++r)
        for (int k = 0; k < 3; ++k) {
            t.rows[r][k].v = r * 10 + k;
            t.rows[r][k].w = 1;
        }

    int (*p)[3] = 0;
    int m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
    p = m;
    struct cell *c = &t.rows[1][2];

    return degree(&g, 0) * 1000 + degree(&g, 2) * 100 + c->v + p[1][2] * 10000
         + (int) sizeof (*t.rows) * 100000 + (int) (p + 1 - p);
}
